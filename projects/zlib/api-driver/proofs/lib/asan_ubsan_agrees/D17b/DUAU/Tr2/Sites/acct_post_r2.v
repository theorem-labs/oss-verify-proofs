(*                      (                          ;            's YES       , message         ;         R3,    ,     ,    ,    ):
   AU SITE acct_post_r2, the ASan+UBSan (AU) twin of       's                                 (        ): the arm-level
   corollaries of                                  (            , row AU_H1_ACCT, proved): each takes an AU arm from an r2 AU
   accounting-tail entry straight to [ArmStmtA.arm_postA librep hp AI glob_shzA F k d m0 gp tp s0 (tt, account_funA (Z.of_N k)
   rcv d4) s RNG]. Tree path D17b/DUAU/Tr2/Sites/acct_post_r2.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.
   USE (an AU arm row, in a Section with Context {rc : runConstT}):
     Hypothesis acct_post_generic_r2A : acct_post_generic_r2A_stmt librep hp AI glob_shzA.   (or _rc2 / _clamp, by the entry)
   Why on r2 AU: in 11-15 the ASan accounting sat in dsl_step's shared epilogue (A_armexitA); on r2 dsl_step is inlined, every
   arm runs the tail itself (        "Arm segments"), so every AU arm needs this corollary (the DU twin's 11-15 sources:
   P_infO_lib.acct_from_tailK + P_tails.tail_generic, composed as every 11-15 arm did).
   Entries (symbol + offset, r2 AU pin 82286177; acct_tailK_r2's A_TAIL_ names):
     acct_post_generic_r2A  target_run+0x35f0  the fold: s6 = k, s4 = rcv (0 <= rcv <= 2), arm_regsA otherwise
     acct_post_rc2_r2A      target_run+0x35ec  [li s4,2] then the fold (s4 any word on entry): rcv = 2
     acct_post_clamp_r2A    target_run+0x35e4  [li a0,2 ; bltu s4,a0 ; li s4,2]: s4 = rc any u64, rcv = min rc 2
   The model side: ArmStmtA.arm_stmtA's [accountD (Z.of_N k) r] is DUA/Sp/ASpPure.account_funA's body (DslRunD l.264), and
   arm_postA's [fl_relA (Z.of_N k) d d'] holds of d' = account_funA (Z.of_N k) rcv d4 by acct_preA's dinv d4 / arm_frame d d4.
   The law premises (                    the AU forms, over the free librep): the 11-15 ASan+UBSan law texts
   Both DUA/Sp/LibRepA.v lib_lawsA fields ll_frameA (l.211-216) and ll_vmA (l.224-225), word for word over the AU vocabulary
   (A_minvA.lib_arenaA / arena_blocks_ofA,          ; lib_arenaA keeps sc_win's block, the tables' window:                 ),
   named lr_frame_lawA / lr_vm_lawA as the DU twin names its two (lr_frame_law / lr_vm_law); and, because MemInvAc carries
   the free Section predicate glob_shzA (which the tail's V stores must keep), the 11-15 arms' GS_FRAME (Both DUA/Sp/A21A.v
   l.86-90, CI = aci AI) as gs_frame_lawA; and the two client-range facts A21A also took (l.91-92: ACI_FILE, ACI_BUF) as
   aci_file_factA / aci_buf_factA, because the AU A_minvA's MemInvAc closing lemma (minvc_close_armA, whose Section
   hypotheses are exactly LR_FRAME / LR_VM / GS_FRAME / ACI_FILE / ACI_BUF) takes them. Statement only. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require VmCells DState ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require acct_tailK_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Section AcctPostA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.

  (** the two law shapes: 11-15 Both DUA/Sp/LibRepA.v lib_lawsA.ll_frameA (l.211-216) and ll_vmA (l.224-225) *)
  Definition lr_frame_lawA : Prop :=
    forall (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (d : DS) (ps : list Z) (LA LBL : list ablk3),
      librep m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a
          \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a
          \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI)
          \/ (exists a', (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a'
                          \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a')
                         /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) ->
         m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
         /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None ->
             wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Definition lr_vm_lawA : Prop :=
    forall (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (d d' : DS) (ps : list Z) (LA LBL : list ablk3),
      librep m d ps LA LBL ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d ->
      librep m d' ps LA LBL.
  (** the frame law of the globals' shadow predicate: 11-15 Both DUA/Sp/A21A.v l.86-90 (GS_FRAME, the Section hypothesis every
      11-15 ASan+UBSan arm took for its Section Variable glob_shzA), with A21A's CI = AMalloc_iface.aci AI (l.81) *)
  Definition gs_frame_lawA : Prop :=
    forall (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem), glob_shzA m ->
      (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
         m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
           = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
         /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None ->
             wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
      glob_shzA m'.
  (** the stdout FILE and its buffer are client image ranges of the heap interface: 11-15 Both DUA/Sp/A21A.v l.91-92
      (ACI_FILE, ACI_BUF), as the AU A_minvA Section hypotheses of the same names (its MemInvAc closing lemma takes them) *)
  Definition aci_file_factA : Prop :=
    exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
               /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232 <= snd iv.
  Definition aci_buf_factA : Prop :=
    exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
               /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024 <= snd iv.

  (** the premises at a tail entry (the DU twin's acct_pre, AU form): the arm's own facts (arm_stmtA's actx_okA, s1 = sp, the
      slot area below the stack top, fpA; acct_tailK_r2's tail_ctxA), the budget of the arm's entry state, the return code's
      and the op's ranges, the relation at the pre-accounting state d4 with V's record c at m4, the arm's frame cells, what
      the arm kept since its entry m0, and d4 an arm-shaped successor of d *)
  Definition acct_preA (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (k : N) (d d4 : DS)
      (m0 m4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
      (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (rcv : Z) (fc : bv 32) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_okA F
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_s1 F = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d
    /\ 0 <= rcv <= 2 /\ Z.of_N k < 256
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.MemInvAc librep hp AI glob_shzA F RNG d4 s m4 c
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.pslotsA F m4
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.pscratchA F m4
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.presFA AI F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.winArmA F) m0 m4
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d4 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d4
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc.

  (** the arm's post as the target of a tail entry: the join, the loop file with s0 kept, the footprint RNG kept *)
  Definition acct_goalA (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (k : N) (d d4 : DS)
      (m0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (rcv : Z) (s0 : word)
      : machine_state -> Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.arm_postA librep hp AI glob_shzA F k d m0
      (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0
      (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N k) rcv d4) s RNG.

  (** +0x35f0, the fold: s6 = k, s4 = rcv *)
  Definition acct_post_generic_r2A_stmt : Prop :=
    lr_frame_lawA -> lr_vm_lawA -> gs_frame_lawA -> aci_file_factA -> aci_buf_factA ->
    forall (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (k : N) (d d4 : DS)
           (m0 m4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
           (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (rcv : Z)
           (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
      acct_preA F RNG k d d4 m0 m4 s c rcv fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG (acct_goalA F RNG k d d4 m0 s rcv s0)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.arm_regsA F ra (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A)
              t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz rcv) (wz (Z.of_N k)) s9 t3 t4 t5 t6)
           FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_GENERIC) fc None m4
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

  (** +0x35ec, [li s4,2] then the fold: rcv = 2, s4 any word *)
  Definition acct_post_rc2_r2A_stmt : Prop :=
    lr_frame_lawA -> lr_vm_lawA -> gs_frame_lawA -> aci_file_factA -> aci_buf_factA ->
    forall (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (k : N) (d d4 : DS)
           (m0 m4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
           (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc)
           (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s9 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
      acct_preA F RNG k d d4 m0 m4 s c 2 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG (acct_goalA F RNG k d d4 m0 s 2 s0)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.arm_regsA F ra (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A)
              t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (Z.of_N k)) s9 t3 t4 t5 t6)
           FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_RC2) fc None m4
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

  (** +0x35e4, the rc clamp: s4 = rc (any u64), rcv = min rc 2 *)
  Definition acct_post_clamp_r2A_stmt : Prop :=
    lr_frame_lawA -> lr_vm_lawA -> gs_frame_lawA -> aci_file_factA -> aci_buf_factA ->
    forall (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (k : N) (d d4 : DS)
           (m0 m4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
           (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (rcz : Z)
           (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
      0 <= rcz < 2^64 ->
      acct_preA F RNG k d d4 m0 m4 s c (Z.min rcz 2) fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG (acct_goalA F RNG k d d4 m0 s (Z.min rcz 2) s0)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.arm_regsA F ra (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A)
              t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz rcz) (wz (Z.of_N k)) s9 t3 t4 t5 t6)
           FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP) fc None m4
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
End AcctPostA.
