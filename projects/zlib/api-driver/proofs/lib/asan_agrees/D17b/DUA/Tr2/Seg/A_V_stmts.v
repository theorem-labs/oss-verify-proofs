(*                          (api r2          ASAN, pin            , lps         ;                 , for                    ,
   its message                ): target_run's VM-frame sub-segments A_V1..A_V6, FIXED STATEMENTS (statements only; nobody
   proves them yet). The ASan twin of                             (plain,         ) and                             (UBSan,
           ), in the 11-15 ASan names (RULING    (c)): the binders, the pre and the post of the 11-15 frag_VOP_stmtA
   (DUA/Sp/ASpFrags.v l.245-259) and the 11-15 VM post vpostA (DUA/Sp/A_fr_V0A.v l.180-189), over           's r2 ASan
   vocabulary D17b/DUA/Tr2/{ASpFrame, ASpInv, ArmStmtA, SpineStmtA, ASpFrags}.
   Module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_V_stmts. It imports D17b/DUA/Tr2/Seg/A_SegBase LAST (spctx_okA,
   sprivXA, jregsA and the A_TR_* cut points;           's        layout, the import block of its A_S06_VOP.v).
   r2 vocabulary changes followed (                 ): flags_slotsA has no status argument; lregsA fixes s5 = 1.
   r2 ASan code read for these statements (          's scratch/tr2-asan.dis, function offsets only; tools             ,
               of           ):
   - VOP head target_run+0x860 (= A_TR_VOP): "if (frame_end == pc) short FAIL" (+0x868 bne), the fetch target_run+0x938
     (bgeu pc,frame_end -> the     ; dsl_u8 inlined with its shadow check, report at target_run+0x5860), sub 8 -> allocs
     target_run+0xa74, sub 0 -> the      target_run+0x970, else the check dispatch target_run+0xa94 (n_chk++, index sub-1
     bounded by bgeu at +0xaa8, unknown sub -> target_run+0x2a48, the VM sub-op table AddrA.a_target_run_7, jr at +0xac8).
   - the seven table words (index sub-1): 1 digest target_run+0xacc, 2 count +0x2a58, 3 last +0x2a1c, 4 live +0x2a30,
     5 slot +0x2a04, 6 obj +0x2a74, 7 alloc +0x2a90.
   - registers at a table target (set by the fetch and the dispatch): a1 = V.prog, a3 = frame_end, a4 = pc - 1, a5 = pc
     (pc after the fetch); a0 = the target, a2 = the table base, a6 = 6 (scratch). Entry reads (            ): digest a3 a5;
     count, last, live, slot, obj a1 a3 a4 a5; alloc none (it reloads pc and frame_end from V); live and slot also read
     s5 (the loop role 1). So V_check_stmtA fixes x11, x13, x14, x15 (the plain statement fixes x10, x11, x13, x14: the
     plain fetch keeps prog in a0 and frame_end in a1).
   - the fail tail target_run+0x4d40: "n_fail++; failed = s4; goto join" (every check arm sets s4 := 1 first, e.g. digest
     at target_run+0xad0); a second entry target_run+0x4d38 reloads s6 and s8 first (after dsl_serialize: obj,     's
     neighbour +0x56fc). The note-then-fail block of the short / unknown lines target_run+0x2ab4.
   - the join target_run+0x56cc (= A_TR_JOIN): jregsA, s4 and s5 free (the join sets s5 := 1 at +0x56d8).
   Who proves what (          rows, the plain split): A_V2_SUB0 = V_check_stmtA 1 (digest); A_V3_SUB23 = V_check_stmtA 3
   (last) and 4 (live); A_V4_SUB14 = V_check_stmtA 2 (count) and 5 (slot); A_V5_SUB5 = V_check_stmtA 6 (obj);
   A_V6_SUB6 = V_check_stmtA 7 (alloc); A_V1_HEAD = V_snap_stmtA. A_S06_VOP proves frag_VOP_stmtA from these (the head walk:
   short frame, fetch, allocs, unknown sub, check dispatch, the fail tail, inside that proof, as 11-15 frag_VOP_proofA).
   Symbol plus offset only. Prove each in its own *_proof.v; never edit this file. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DriverD DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.   (* LAST: spctx_okA, sprivXA, jregsA, A_TR_* *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

(** the local names of           's DUA/Tr2/Seg files (A_S06_VOP.v l.43-48), Abbreviation keyword (Rocq 9.2) *)
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.

(** ** The r2 ASan VM-frame labels (target_run + offset; the A_TR_* style of ASpFrags) *)
Definition A_V_FETCH : Z := AddrA.f_target_run + 0x938.     (** the fetch: pc < frame_end ? sub = dsl_u8(V) : the      *)
Definition A_V_SNAP : Z := AddrA.f_target_run + 0x970.      (** sub 0, or the clamped fetch at pc >= frame_end *)
Definition A_V_ALLOCS : Z := AddrA.f_target_run + 0xa74.    (** sub 8: "allocs n=%u" (not a check) *)
Definition A_V_CHK : Z := AddrA.f_target_run + 0xa94.       (** the check dispatch: n_chk++, the table jump at +0xac8 *)
Definition A_V_UNKNOWN : Z := AddrA.f_target_run + 0x2a48.  (** sub > 8: the unknown FAIL line *)
Definition A_V_DIGEST : Z := AddrA.f_target_run + 0xacc.    Definition A_V_COUNT : Z := AddrA.f_target_run + 0x2a58.
Definition A_V_LAST : Z := AddrA.f_target_run + 0x2a1c.     Definition A_V_LIVE : Z := AddrA.f_target_run + 0x2a30.
Definition A_V_SLOT : Z := AddrA.f_target_run + 0x2a04.     Definition A_V_OBJ : Z := AddrA.f_target_run + 0x2a74.
Definition A_V_ALLOC : Z := AddrA.f_target_run + 0x2a90.
(** the check arm of sub 1..7 (the VM sub-op table word sub - 1) *)
Definition A_V_ENTRY (sub : Z) : Z :=
  if sub =? 1 then A_V_DIGEST else if sub =? 2 then A_V_COUNT else if sub =? 3 then A_V_LAST else if sub =? 4 then A_V_LIVE
  else if sub =? 5 then A_V_SLOT else if sub =? 6 then A_V_OBJ else A_V_ALLOC.
Definition A_V_TFAIL : Z := AddrA.f_target_run + 0x4d40.     (** n_fail++, failed = s4 (= 1), then the join *)
Definition A_V_TFAIL_RL : Z := AddrA.f_target_run + 0x4d38.  (** the same after reloading s6 and s8 *)
Definition A_V_NOTE_FAIL : Z := AddrA.f_target_run + 0x2ab4. (** dsl_vnote(V, a1, ...) then the fail tail *)

(** the D-state after the fetch of [sub] and the CHECK arms' "n_chk++" (P_V_stmts.vchk_d) *)
Definition vchk_dA (d : DS) : DS := sd_n_chk (sd_pc d (d_pc d + 1)) (d_n_chk d + 1).
(** numeric headroom the arms need (17 lines of <= 239 bytes, one n_fail bump; P_V_stmts.aroom) *)
Definition aroomA (d : DS) : Prop := d_n_fail d + 16 < 2^63 /\ d_out_bytes d + 2^16 < 2^63 /\ d_n_chk d + 16 < 2^63.

Section VStmtsA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  (** the exit path's cells (frag_VOP_stmtA's premise: the refusing serializer of the      and obj lines) *)
  Variable exit_kitA : mem -> Prop.

  #[local] Abbreviation TGT := (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvA librep hp AI glob_shzA).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFA F SPE)).

  (** the common POST of every VM piece: at the join, under MINV of the piece's final D-state, the frame record T', the
      footprint kept (11-15 A_fr_V0A.v:180 vpostA, which is frag_VOP_stmtA's post) *)
  Definition vpostA (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (T : atrsA) (sv : svregs) (m : mem)
      : unit * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun r st' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
      /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y28 y29 y30 y31 : word)
                (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (T' : atrsA),
        ms' = MS (jregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y28 y29 y30 y31)
                 FR' (wz A_TR_JOIN) fc' None m' (seg_rom psegs)
        /\ frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ sprivXA F SPE T' sv m' /\ slots_invA F K T' /\ PRES F SPE m m'
        /\ (forall af, flags_slotsA T af -> flags_slotsA T' af)
        /\ at_rep T' = at_rep T.

  (** a CHECK arm (sub in 1..7), entered from the VM sub-op table with the fetch and n_chk++ done ([d] = that state):
      x11 = prog, x13 = frame_end, x14 = pc - 1, x15 = pc *)
  Definition V_check_stmtA (sub : Z) : Prop :=
    forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) (T : atrsA) (sv : svregs)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivXA F SPE T sv m -> slots_invA F K T -> dconstA K d -> dinv d ->
      aroomA d -> frm0 fc -> exit_kitA m ->
      1 <= d_pc d -> znth (d_prog d) (d_pc d - 1) = sub ->
      x11 = wz (ac_pay F) -> x13 = wz (d_fe d) -> x14 = wz (d_pc d - 1) -> x15 = wz (d_pc d) ->
      ImplA.implMDA RNG ((ok <- vop_checkD psa_so set_so_psa TGT sub ;; if ok then ret tt else chk_fail) d) st
        (vpostA F K SPE RNG T sv m)
        (MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
            FR (wz (A_V_ENTRY sub)) fc None m (seg_rom psegs)).

  (** the      (sub 0, or the clamped fetch at pc >= frame_end), entered at A_V_SNAP; no a-register fixed (two paths
      reach it and the      code reads none of them, as the plain and UBSan V_snap_stmt) *)
  Definition V_snap_stmtA : Prop :=
    forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) (T : atrsA) (sv : svregs)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivXA F SPE T sv m -> slots_invA F K T -> dconstA K d -> dinv d ->
      aroomA d -> frm0 fc -> exit_kitA m ->
      ImplA.implMDA RNG (dsl_snapD psa_so set_so_psa TGT d) st (vpostA F K SPE RNG T sv m)
        (MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
            FR (wz A_V_SNAP) fc None m (seg_rom psegs)).

  (** the CHECK arms' common midpoint (P_V_stmts.chk_mid): the arm's own code is done ([ok] computed, the line written);
      the machine sits at the join (ok) or at the fail tail A_V_TFAIL (not ok), with s4 = 1 (the tail stores s4 as
      [failed]) and s2, s3, s5 arbitrary *)
  Definition chk_midA (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (T : atrsA) (sv : svregs) (m0 : mem)
      (r : bool * DS) (st' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
    /\ exists (y1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 y18 y19 y21 t3 t4 t5 t6 : word)
              (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (T' : atrsA),
      ms' = MS (jregsA F SPE y1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 y18 y19 (wz 1) y21 t3 t4 t5 t6)
               FR' (wz (if fst r then A_TR_JOIN else A_V_TFAIL)) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ sprivXA F SPE T' sv m' /\ slots_invA F K T' /\ PRES F SPE m0 m'
      /\ (forall af, flags_slotsA T af -> flags_slotsA T' af)
      /\ at_rep T' = at_rep T
      /\ d_n_fail (snd r) + 2 < 2^63.
End VStmtsA.
