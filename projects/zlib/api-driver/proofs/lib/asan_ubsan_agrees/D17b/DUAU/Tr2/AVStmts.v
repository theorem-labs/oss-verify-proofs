(*                         (for                     ,                     step 3; api r2          ASAN+UBSAN, pin            
   82286177, lps         ): D17b/DUAU/Tr2/AVStmts.v = target_run's VM-frame sub-segment statements AU_V1..AU_V6 over
              's AU vocabulary D17b/DUAU/Tr2/{ASpFrame, ASpInv, ArmStmtA, SpineStmtA, ASpFrags}. Statements only.
   The AU twin of                             (plain) and                     (ASan): the same model actions (vop_checkD,
   chk_fail, dsl_snapD), the pre and the post of ASpFrags.frag_VOP_stmtA (its post is vpostA below, word for word), the AU
   cut-point labels and register facts read off the AU listing (            dis/target_run.rel.dis; reaching definitions
   by            's               over the AU CFG; symbol plus offset only):
   - VOP head target_run+0x640 (= ASpFrags.A_TR_VOP): s4 := 16; "if (frame_end == pc) short FAIL" (+0x64c); the fetch
     target_run+0x740: sub := dsl_u8(V) (out of line; it returns 0 at pc >= frame_end, so the      has one entry);
     sub 8 -> allocs +0x858; sub 0 -> falls into the      +0x75c with a0 = 0; else the check dispatch +0x874: n_chk++,
     sub - 1 bounded by bgeu (unknown sub -> +0x24dc), the VM sub-op table AddrAU.a_target_run_7, jr at +0x8a8.
   - the seven table words (index sub - 1;                           ): 1 digest +0x8ac, 2 count +0x24ec, 3 last +0x24a8,
     4 live +0x24c0, 5 slot +0x248c, 6 obj +0x250c, 7 alloc +0x252c.
   - entry reads: no check arm reads an a-register at its entry (each reloads pc and frame_end through s10); s4 = 16 (set
     at +0x640) is live into slot and obj, so V_check_stmtA pins x20 (s4) = 16 (it holds on every dispatch path); live and
     slot compare with s8 = 1, lregsA's fixed word. The     's live-slot count starts from a0 = 0 (+0x770 adds to a0),
     so V_snap_stmtA pins x10 = 0; s4 is dead there.
   - the fail tail target_run+0x2788: "n_fail++; failed := s8 (= 1); goto join" (no register premise: s8 is fixed); the
     note-then-fail block +0x254c (dsl_vnote(V, a1, ..), then the fail tail); the unknown line +0x24dc.
   - the join target_run+0x3648 (= ASpFrags.A_TR_JOIN): lregsA, s2 s3 s4 s6 s9 free (no separate join file in AU).
   - the      and obj call dsl_serialize: ArmStmtA.ser_stmtA / ser_none_stmtA / ser_refuse_stmtA take the free fake slots
     of classes 2 and 1, so the VM pieces take them as frag_VOP_stmtA does, and exit_kitA (the refusing serializer).
   Who proves what (           md5         , the plain split): AU_V2_SUB0 = V_check_stmtA 1 (digest); AU_V3_SUB23 =
   V_check_stmtA 3 (last) and 4 (live); AU_V4_SUB14 = V_check_stmtA 2 (count) and 5 (slot); AU_V5_SUB5 = V_check_stmtA 6
   (obj); AU_V6_SUB6 = V_check_stmtA 7 (alloc); AU_V1_HEAD = V_snap_stmtA. AU_S06_VOP proves frag_VOP_stmtA from these
   (the head walk: short frame, fetch, allocs, unknown sub, check dispatch, the fail tail, inside that proof, as plain).
   Prove each in its own *_proof.v; never edit this file. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DriverD DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrags.   (* LAST: spctx_okA, A_TR_VOP, A_TR_JOIN *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.

(** ** The AU VM-frame labels (target_run + offset; the A_TR_* style of ASpFrags) *)
Definition A_V_FETCH : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x740)).     (** sub := dsl_u8(V) *)
Definition A_V_SNAP : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x75c)).      (** sub 0 (a0 = 0) *)
Definition A_V_ALLOCS : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x858)).    (** sub 8: "allocs" (not a check) *)
Definition A_V_CHK : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x874)).       (** the check dispatch: n_chk++, the table jump at +0x8a8 *)
Definition A_V_UNKNOWN : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x24dc)).  (** sub > 8: the unknown FAIL line *)
Definition A_V_DIGEST : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x8ac)).
Definition A_V_COUNT : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x24ec)).
Definition A_V_LAST : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x24a8)).
Definition A_V_LIVE : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x24c0)).
Definition A_V_SLOT : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x248c)).
Definition A_V_OBJ : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x250c)).
Definition A_V_ALLOC : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x252c)).
(** the check arm of sub 1..7 (the VM sub-op table word sub - 1) *)
Definition A_V_ENTRY (sub : Z) : Z :=
  if sub =? 1 then A_V_DIGEST else if sub =? 2 then A_V_COUNT else if sub =? 3 then A_V_LAST else if sub =? 4 then A_V_LIVE
  else if sub =? 5 then A_V_SLOT else if sub =? 6 then A_V_OBJ else A_V_ALLOC.
Definition A_V_TFAIL : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x2788)).    (** n_fail++, failed := s8 (= 1), then the join *)
Definition A_V_NOTE_FAIL : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x254c)). (** dsl_vnote(V, a1, ..) then the fail tail *)

(** the D-state after the fetch of [sub] and the CHECK arms' "n_chk++" (P_V_stmts.vchk_d) *)
Definition vchk_dA (d : DS) : DS :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_n_chk
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_pc d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d + 1))
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_chk d + 1).
(** numeric headroom the arms need (17 lines of <= 239 bytes, one n_fail bump; P_V_stmts.aroom) *)
Definition aroomA (d : DS) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_fail d + 16 < 2^63
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d + 2^16 < 2^63
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_chk d + 16 < 2^63.

Section VStmtsA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable librep : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  (** the exit path's cells (frag_VOP_stmtA's premise: the refusing serializer of the      and obj lines) *)
  Variable exit_kitA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.

  #[local] Abbreviation TGT := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.MemInvA librep hp AI glob_shzA).
  #[local] Abbreviation PRES F SPE := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.presFA AI F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.winFA F SPE)).

  (** the common POST of every VM piece: at the join, under MINV of the piece's final D-state, the slot record s', the
      footprint kept = frag_VOP_stmtA's post (ASpFrags), word for word *)
  Definition vpostA (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA) (K : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.spconst) (SPE : Z) (RNG : footprint)
      (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.trslotsA) (sv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.svregs) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem)
      : unit * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> footprint -> machine_state -> Prop :=
    fun r st' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG RNG'
      /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31 : word)
                (FR' : bvmap 5 word) (fc' : bv 32) (m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (s' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.trslotsA),
        ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31)
                 FR' (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_JOIN) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.sprivA F SPE s' sv m'
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.slots_invA F K s' /\ PRES F SPE m m'
        /\ (forall af, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.flags_slotsA s af -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.flags_slotsA s' af)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_rep s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_rep s.

  (** a CHECK arm (sub in 1..7), entered from the VM sub-op table with the fetch and n_chk++ done ([d] = that state);
      s4 = 16 (the VOP head's, live into slot and obj); no a-register fixed (no arm reads one at its entry) *)
  Definition V_check_stmtA (sub : Z) : Prop :=
    forall (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA) (K : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
           (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.trslotsA) (sv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.svregs)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.spctx_okA F K SPE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG -> MINV F RNG d st m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.sprivA F SPE s sv m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.slots_invA F K s ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.dconstA K d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d -> aroomA d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> exit_kitA m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) 2 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) 1 ->
      1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d - 1) = sub ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
        ((ok <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.vop_checkD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa TGT sub ;;
          if ok then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret tt else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_fail) d) st
        (vpostA F K SPE RNG s sv m)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz 16) x22 x25 x28 x29 x30 x31)
            FR (wz (A_V_ENTRY sub)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

  (** the      (sub 0), entered at A_V_SNAP by the fall-through of the fetch's tests with a0 = 0 (its live-slot count
      starts there); s4 dead *)
  Definition V_snap_stmtA : Prop :=
    forall (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA) (K : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
           (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.trslotsA) (sv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.svregs)
           (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.spctx_okA F K SPE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG -> MINV F RNG d st m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.sprivA F SPE s sv m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.slots_invA F K s ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.dconstA K d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d -> aroomA d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> exit_kitA m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) 2 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) 1 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dsl_snapD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa TGT d) st
        (vpostA F K SPE RNG s sv m)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.lregsA F SPE x1 x5 x6 x7 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
            FR (wz A_V_SNAP) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

  (** the CHECK arms' common midpoint (P_V_stmts.chk_mid): the arm's own code is done ([ok] computed, the line written);
      the machine sits at the join (ok) or at the fail tail A_V_TFAIL (not ok); the five free words arbitrary (the tail
      stores s8 = 1, lregsA's fixed word, as [failed]) *)
  Definition chk_midA (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA) (K : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.spconst) (SPE : Z) (RNG : footprint)
      (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.trslotsA) (sv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.svregs) (m0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem)
      (r : bool * DS) (st' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG RNG'
    /\ exists (y1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 y18 y19 y20 y22 y25 t3 t4 t5 t6 : word)
              (FR' : bvmap 5 word) (fc' : bv 32) (m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (s' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.trslotsA),
      ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.lregsA F SPE y1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 y18 y19 y20 y22 y25 t3 t4 t5 t6)
               FR' (wz (if fst r then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_JOIN else A_V_TFAIL)) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.sprivA F SPE s' sv m'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.slots_invA F K s' /\ PRES F SPE m0 m'
      /\ (forall af, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.flags_slotsA s af -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.flags_slotsA s' af)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_rep s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_rep s
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_fail (snd r) + 2 < 2^63.
End VStmtsA.
