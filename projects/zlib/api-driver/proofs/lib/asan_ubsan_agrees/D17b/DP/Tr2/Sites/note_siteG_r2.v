(*                         , R3 site statement note_siteG_r2. 11-15                                     (note_siteG), its post
   A_noteGO.v:63 (noteG_post) and footprint A_noteGO.v:59 (noteW_G). Tree path: D17b/DP/Tr2/Sites/note_siteG_r2.v.
   Carried to r2 (nothing stronger): the r2 vocabulary D17b/DP/Tr2/{ArmStmtP, PSpFrame} (V at SPF + P_V_OFF = SPF + 520; the
   stack-word bound literal 536 -> 520), r2 addresses through w2's D17b/DP/AddrP (dsl_note, the stdout FILE and its buffer).
   r2 code check (symbol+offset,                *.txt): dsl_note+0x0..+0x44 and dsl_vnote_v+0x0..+0xc0 have the 11-15 shape
   offset for offset (vsnprintf call +0x20, tail +0x38, fold loop +0x64..+0x78, emit +0x94..+0xac, epilogue +0xb0).
   So that this file needs no unbuilt image-dependent module, the helper definitions are copied here with suffix _r2, bodies
   word for word: P_vnote.v:35-47 (P_VNOTE_DEPTH, DSL_OUT_MAX, DSL_LINE_CLIP, vnote_vmc_f, vnote_emitted), PA_model.v:84
   (vnote_d), Pf_iface.v:37-68 (fmt_static, str_pad, str_static, arg_static, args_static). The proof (      ) shows each equal
   to the library's own by reflexivity. P_VNOTE_DEPTH_r2 = 64 (dsl_note) + 272 (dsl_vnote_v) + VSN_DEPTH 5856 (Pf, the 11-15
   vsnprintf chain;        checks the r2 chain). Use as a Section hypothesis: [Hypothesis note_siteG_r2 : note_siteG_r2_stmt.]
   (closed over librep, hp with the 11-15 Section's LR_FRAME, LR_VM, TW as premises:    's pending representation fits).
   REVISION 2 (   ,     notice): the _r2 helpers are now notations for the library constants (see below); statement shape and
   every name unchanged. Old text:                                               *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Pf_iface.   (* revision 2: the helpers' home modules, used qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require P_vnote PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** ** REVISION 2 (                        ,    ): the helpers are the library's own constants, not copies. Until then they were
    word-for-word copies; the library modules are now built in       (Tr2/Sp/P_vnote          by       , Tr2/Sp/PA_model
             by       , Pf/Pf_iface          by       ). Every _r2 name stays, as a notation, so texts written against it
    keep compiling (unfold / cbn / patterns see the library constant). *)
Abbreviation P_DSL_NOTE_r2 := P_vnote.P_DSL_NOTE (only parsing).
Abbreviation P_VNOTE_DEPTH_r2 := P_vnote.P_VNOTE_DEPTH (only parsing).
Abbreviation DSL_OUT_MAX_r2 := P_vnote.DSL_OUT_MAX (only parsing).
Abbreviation DSL_LINE_CLIP_r2 := P_vnote.DSL_LINE_CLIP (only parsing).
Abbreviation vnote_emitted_r2 := P_vnote.vnote_emitted (only parsing).
Abbreviation vnote_vmc_f_r2 := P_vnote.vnote_vmc_f (only parsing).
Abbreviation vnote_d_r2 := PA_model.vnote_d (only parsing).
Abbreviation fmt_static_r2 := Pf_iface.fmt_static (only parsing).
Abbreviation str_pad_r2 := Pf_iface.str_pad (only parsing).
Abbreviation str_static_r2 := Pf_iface.str_static (only parsing).
Abbreviation arg_static_r2 := Pf_iface.arg_static (only parsing).
Abbreviation args_static_r2 := Pf_iface.args_static (only parsing).

Section NoteSiteGr2.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  #[local] Abbreviation mem := (word -> option byte).

  (** the note's memory footprint: stack below [sp], V's output accounting cells, the stdout FILE, its buffer (A_noteGO.v:59) *)
  Definition noteW_G_r2 (F : actxP) (sp : Z) : list (Z * Z) :=
    [(ac_lo F, sp); (ac_sp F + P_V_OFF + 144, ac_sp F + P_V_OFF + 168); (AddrP.d___stdout_FILE, AddrP.d___stdout_FILE + 232);
     ((addr! (AddrP.d_stdout__buf + 0x8)), (addr! (AddrP.d_stdout__buf + 0x8)) + 1024)].

  (** the note post: callee-saved registers kept, the invariant re-packaged, the frame cells intact (A_noteGO.v:63) *)
  Definition noteG_post_r2 (F : actxP) (sp : Z) (d : DS) (c : vmc) (l : list Z) (m : mem) (frame : list cell)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : unit * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ snd r = vnote_d_r2 true l d
      /\ MemInvPc librep hp F (snd r) st' m' (vnote_vmc_f_r2 true l c (zlength l) (vnote_emitted_r2 c (zlength l)))
      /\ rw_cells psegs m' sp frame
      /\ presP F (winVP F) m m'
      /\ munch (noteW_G_r2 F sp) m m' /\ wmono psegs m m'.

  (** dsl_note(V, fmt, a2..a7, stack words) called at ANY 16-aligned sp below SPF with the caller's frame cells [sp, SPF)
      (A_noteGO.v:74; the stack words may sit at [sp, V)): the body of the lemma inside its Section *)
  Definition note_siteG_r2_body : Prop :=
    forall F (sp : Z) (d : DS) st m c (fmt line : list Z) (args : list parg) (A : Z) (stw : list word) (frame : list cell)
      (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> MemInvPc librep hp F d st m c ->
    rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F -> sp mod 16 = 0 -> ac_lo F + P_VNOTE_DEPTH_r2 <= sp ->
    bytes_at psegs m sp (u64s stw) ->
    fmt_static_r2 A fmt = true -> args_static_r2 ([x12; x13; x14; x15; x16; x17] ++ stw) args -> renders fmt args line ->
    fp_calls (length fmt) fmt args = [] -> 1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
    sp + 8 * zlength stw <= ac_sp F + 520 ->   (* r2: 520 = P_V_OFF as a literal (11-15: 536) *)
    d_out_bytes d + 239 < 2^63 -> frm0 fc ->
    implM psegs (znote ps_so set_so_ps line d) st
      (noteG_post_r2 F sp d c line m frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + P_V_OFF)) (wz A) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DSL_NOTE_r2) fc None m (seg_rom psegs)).
End NoteSiteGr2.

(** the 11-15 Section hypotheses of A_noteGO (A_noteGO.v:49-54), as shapes over any representation [P] *)
Definition LR_FRAME_law (P : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop) : Prop :=
  forall m m' d ps LA LBL, P m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> P m' d ps LA LBL.
Definition LR_VM_law (P : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop) : Prop :=
  forall m d d' ps LA LBL, P m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> P m d' ps LA LBL.

(** THE SITE STATEMENT = the 11-15 lemma A_noteGO.note_siteG after its Section closes, carried to r2: for ANY representation
    with the frame and vm laws (so a segment may use it at    's pending representation), under TW. Use as
    [Hypothesis note_siteG_r2 : note_siteG_r2_stmt.] and call it as the 11-15 text calls note_siteG:
    [note_siteG_r2 librep hp LR_FRAME LR_VM TW F sp ...]. *)
Definition note_siteG_r2_stmt {rc : runConstT} : Prop :=
  forall (librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlib.zobj -> Z -> Prop),
    LR_FRAME_law librep -> LR_VM_law librep -> towrite_stmt -> note_siteG_r2_body librep hp.
