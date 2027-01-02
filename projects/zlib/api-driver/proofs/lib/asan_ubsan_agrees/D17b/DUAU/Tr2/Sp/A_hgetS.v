(*                      (                   ,            's YES       ;         R3,    ,     ,    ,    ): AU SITE hget_siteA_stmt,
   the r2 ASan+UBSan form of the 11-15 ASan+UBSan statement D17b/Both/DUA/Sp/A_hgetS.v (            unreplayed, md5
   9dc3bdd1ef4454082b68accbb656b00e; 0 replay lines), first carried by retarget           (port_r4 +              paths only;
   retarget_r5: no literal; namecheck / decscan / codebound: clean), then RE-DESIGNED for the inlined r2 arms exactly as
            's want_def_siteA_r2 (           's YES       , its r2       ). Tree path D17b/DUAU/Tr2/Sp/A_hgetS.v, module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetS. Use as a Section Hypothesis named hget_siteA : hget_siteA_stmt
   librep hp AI glob_shzA. dsl_hget is BYTE-EQUAL to 11-15 on the AU pin (                     asan-ubsan dsl_hget 72/72);
   its machine walk is          's D17b/DUAU/Tr2/Sp/A_hgetAW.dsl_hget_specA (               ), which takes the out address
   OA anywhere apart from V and the program with OA's 8 shadow bytes zero.
   An arm calls dsl_hget(V, kind, &n), the model's DslPrimD.dsl_hget Lz kind (AU_A27: kind = 1 + kf at target_run+0x8ec).
   RE-DESIGN against the 11-15 text (each change forced by the r2 inlined arms; everything else is the 11-15 text, renamed):
   - THE CALL'S sp AND THE OUT CELL. In 11-15 the arm called dsl_hget from dsl_step's own frame, the out slot among the
     frame cells at sp (flo ++ C8 hv0 :: fhi, sp + size = ac_sp F). On r2 the arm runs at sp = ac_sp F (ArmStmtA's arm
     premise ac_s1 F = ac_sp F) and the out cell n is the scratch word at s1 + 504 (ASpFrame.A_SCR4, inside pscratchA):
     AU_A27's `sd zero,504(s1) ; add a2,s1,504 ; mv a1,s2 ; mv a0,s10 ; jal dsl_hget` (target_run+0x8ec .. +0x900,          
     dis/target_run.au.dis). So the premises are OA = ac_s1 F + A_SCR4 with a C8 cell there, its 8 shadow bytes zero
     (dsl_hget's ASan check before `*OA = n`, A_hgetAW +0xb8), OA + 8 <= al_top (fpA's range) and OA + 8 <= ac_ab F (the
     post's rauxv_okA), as want_def_siteA_r2's hn clause; the frame cells (flo, fhi) and their premises go; the room stays
     as two premises an arm discharges from MemInvAc (stk_shz0 / stk_shw at ac_sp F over HG_STACK_A), with the proved
     HG_STACK_A_room;
   - THE POST'S WINDOW. OA lies above ac_sp F, inside aclientA's range, so the post keeps presFA over hgWinA F OA = winVA F
     \/ the out word (want_def_siteA_r2's hnWinA) and states the out cell (11-15: in the frame cells);
   - the footprint relation is AFpZone.fpk (ac_L F) RNG RNG' (arm_stmtA's, as want_def_siteA_r2), for 11-15's fp_le.
   Callers close the [OA, OA + 8) window with          's shared A_hnslotA (7d3bad8d), as want_def_siteA_r2's callers do.
   APPROVED by                    (statement as sent, md5          before this header line). Statement only. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface ABase AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA ASpFrame StackA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hgetA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** dsl_hget's own frame and the room below its sp (A_hgetA / A_hgetAW: the window (sp - 64, sp); 48 bytes on the pin, no
    call below it but dsl_u8's 16; the 11-15 both value) *)
Definition HG_STACK_A : Z := 64.
(** the room check: arm_stmtA gives the stack below sp only over ARM_STACK_A *)
Lemma HG_STACK_A_room : HG_STACK_A <= ARM_STACK_A.
Proof. unfold HG_STACK_A, ARM_STACK_A. lia. Qed.

(** what dsl_hget may write at / above the arm's sp: V, and the out word (want_def_siteA_r2's hnWinA) *)
Definition hgWinA (F : actxA) (OA : Z) (a : Z) : Prop := winVA F a \/ OA <= a < OA + 8.

Section HgetS.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** the site's post: back at the arm's return address with sp = ac_sp F, gp, tp and the callee-saved registers, a0 = the
      payload's word (0 on a miss); the invariant closed at the model's D-state; the out cell; the arm-level preservation
      over V and the out word; the model frame; the handles, the words and the arena kept; the model's result *)
  Definition hgA_postA (F : actxA) (d : DS) (m : mem) (c : vmc) (OA : Z) (kind : Z) (hv0 : word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      : option (N * handle zobj) * DS -> PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' => let '(g, d') := r in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (c' : vmc)
             (pv : Z) (hv' : word),
        ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (wz pv) a1 a2 a3 a4 a5 a6 a7
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR' (ret_pc x1) fc' None m' (seg_rom psegs)
        /\ frm0 fc' /\ MemInvAc librep hp AI glob_shzA F RNG' d' s' m' c'
        /\ rw_cells psegs m' OA [C8 hv']
        /\ presFA AI F (hgWinA F OA) m m' /\ dinv d' /\ mfA 1 d d'
        /\ d_h d' = d_h d /\ pws c' = pws c /\ mv_arena c' = mv_arena c /\ d_arena d' = d_arena d
        /\ match g with
           | None => pv = 0 /\ hv' = hv0
           | Some (slot, e) =>
               0 < pv < 2^64 /\ (slot < 16)%N /\ nthN slot (d_h d') h_empty = e /\ h_kind e = kind
               /\ nthN slot (pws c') 0 = pv /\ 0 <= h_n e < 2^64 /\ hv' = wz (h_n e)
           end.

  Definition hget_siteA_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem)
           (c : vmc) (LA LBL : list ablk3) (errv : word) (kind OA : Z) (hv0 : word)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> dinv d ->
      (* r1 (         's FIT       ): a live kind (K_RAW .. K_INF), so a hit's payload is a library object, pv <> 0 *)
      0 < zlength (d_prog d) -> 1 <= kind <= 4 ->
      (* r2: the call sp is ac_sp F (= s1); the out cell is the scratch word at s1 + 504 holding some word, its 8 shadow
         bytes zero, in the footprint (below al_top) and below the auxv area (rauxv_okA at ac_ab) *)
      ac_s1 F = ac_sp F -> OA = ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 ->
      rw_cells psegs m OA [C8 hv0] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m OA 8 ->
      OA + 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> OA + 8 <= ac_ab F ->
      (* the room below the call sp for dsl_hget, zero shadow and writable shadow (an arm has both over ARM_STACK_A in
         MemInvAc; HG_STACK_A_room) *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m (ac_sp F) HG_STACK_A ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw psegs m (ac_sp F) HG_STACK_A ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget DslZlib.Lz kind d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ hgA_postA F d m c OA kind hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz kind) (wz OA)
                 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_hgetA.A_DSL_HGET) fc None m (seg_rom psegs)).
End HgetS.
