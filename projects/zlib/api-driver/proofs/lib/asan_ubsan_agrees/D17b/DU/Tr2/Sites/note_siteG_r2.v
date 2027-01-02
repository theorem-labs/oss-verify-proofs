(* revision 2 (         ,                  ,           ,       's request): the copied _r2 helpers are now only-parsing
   Abbreviations of the DU library constants built in       (D17b/DU/Tr2/Sp/P_vnote 893b43ca, D17b/DU/Tr2/Sp/PA_model
   363bff19, D17b/DU/Pf/Pf_iface 295cad12), as       's plain revision 2; names and statement shapes unchanged. *)
(*                              R3 site statement note_siteG_r2, UBSan (DU) TWIN (           ,    ) of       's
                                 (md5 of the plain text in                    ). Tree path: D17b/DU/Tr2/Sites/note_siteG_r2.v.
   11-15 sources: w2 D17b/DP/Sp/A_noteGO.v:74 (note_siteG, the inlined-arm edition: any 16-aligned sp below SPF, the caller's
   frame cells as a parameter), its post :63, its footprint :59; the UBSan values from 11-15 D17b/DU/Sp/A_noteG.v:51-78
   (U_DSL_NOTE, the stdout FILE and its buffer + 0x8) and D17b/DU/Sp/U_vnote.v:44 (VNOTE_DEPTH = 6192, as plain).
   Carried to r2 UBSan (nothing stronger): the vocabulary D17b/DU/Tr2/{ArmStmtP, PSpFrame} (V at SPF + P_V_OFF = SPF + 504;
   the plain twin's stack-word bound literal 520 -> 504), r2 UBSan addresses through              , the UBSan Pf_iface /
   F_printf_iface (STATIC_SPLIT, towrite_stmt). Text otherwise       's word for word, the helper copies (suffix _r2) included
   (their 11-15 UBSan bodies, D17b/DU/Pf/Pf_iface.v:37-68, are the same words). Proof owner:        (   ).
   Use as a Section hypothesis: [Hypothesis note_siteG_r2 : note_siteG_r2_stmt.] *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Pf_iface.   (* revision 2: the helpers' home modules, used qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require P_vnote PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** ** the helpers: only-parsing abbreviations of the DU library constants (revision 2) *)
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

  (** the note's memory footprint: stack below [sp], V's output accounting cells, the stdout FILE, its buffer (A_noteGO.v:59;
      UBSan addresses A_noteG.v:52) *)
  Definition noteW_G_r2 (F : actxP) (sp : Z) : list (Z * Z) :=
    [(ac_lo F, sp); (ac_sp F + P_V_OFF + 144, ac_sp F + P_V_OFF + 168); (AddrU.d___stdout_FILE, AddrU.d___stdout_FILE + 232);
     ((addr! (AddrU.d_stdout__buf + 0x8)), (addr! (AddrU.d_stdout__buf + 0x8)) + 1024)].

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
    sp + 8 * zlength stw <= ac_sp F + 504 ->   (* r2 UBSan: 504 = P_V_OFF as a literal (plain r2: 520; 11-15: 536) *)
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

(** THE SITE STATEMENT = the 11-15 lemma A_noteGO.note_siteG after its Section closes, carried to r2 UBSan: for ANY
    representation with the frame and vm laws, under TW. Use as [Hypothesis note_siteG_r2 : note_siteG_r2_stmt.] and call it
    as the 11-15 text calls note_siteG: [note_siteG_r2 librep hp LR_FRAME LR_VM TW F sp ...]. *)
Definition note_siteG_r2_stmt {rc : runConstT} : Prop :=
  forall (librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlib.zobj -> Z -> Prop),
    LR_FRAME_law librep -> LR_VM_law librep -> towrite_stmt -> note_siteG_r2_body librep hp.
