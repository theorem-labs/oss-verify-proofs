(*                      (AU_A06;            's YES          ;         R3,    ,     ,    ,    ): AU SITE stage_siteAo_r2, the r2
   ASan+UBSan form of the 11-15 ASan+UBSan statement D17b/Both/DUA/Sp/A_stageSo.v stage_siteAo_stmt (            unreplayed
   edition; 0 replay lines), carried to the AU vocabulary D17b/DUAU/Tr2 and the AU kits D17b/DUAU/Tr2/Sp/{A_minvA, A_ksiteS,
   AKitDefs} (           ,          ). Tree path D17b/DUAU/Tr2/Sites/stage_siteAo_r2.v, module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.
   Use as a Section Hypothesis named stage_siteAo_r2 : stage_siteAo_r2_stmt librep hp AI glob_shzA.
   An arm calls stage_bytes(V, D, cap_i, kind), the model's stageD, with D the pointer in scratch buffer i's cell.
   CHANGES against the 11-15 text: renames only (AddrA -> AddrAU, DAImg -> DAUImg, Both/DUA, Both/D6A, Both/AsanW,
   Both/DslSpec -> DUAU/Tr2; A_hsiteA.dkeepA -> AKitDefs.dkeepA, the one AU copy; the statement name gets _r2). Checked on the
   r2 AU pin (symbol plus offset): stage_bytes keeps its 48-byte frame (`add sp,sp,-48` at stage_bytes+0x0); its callees are
   dsl_u8, dsl_hget, dsl_fill (16-byte frame, no call but the ASan report stubs), dsl_take and __asan_memcpy (+0xfc), so the
   deepest window is still __asan_memcpy's 4096 and STAGE_STACK_A = 48 + 4096 stands (my dis/au_stage_bytes.dis,
   dis/au_dsl_fill.dis). The call sp form (sp <= ac_sp F, room above ac_lo) already covers the r2 inlined arms' call at
   sp = ac_sp F. Statement only. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import AKitDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_STAGE : Z := AddrAU.f_stage_bytes.
(** the site's stack below the caller's sp: stage_bytes' 48-byte frame and its deepest callee, __asan_memcpy's
    runtime window (D6A/Callee6a.AM_STK = 4096) below it (dsl_take's, dsl_hget's, dsl_u8's and dsl_fill's frames lie
    inside) *)
Definition STAGE_STACK_A : Z := 48 + 4096.
(** the room check             asked for: arm_stmtA gives the stack below sp only over ARM_STACK_A *)
Lemma STAGE_STACK_A_room : STAGE_STACK_A <= ARM_STACK_A.
Proof. unfold STAGE_STACK_A, ARM_STACK_A. lia. Qed.
(** scratch buffer i's cell (on ASan sc_in, sc_out and sc_dict are separate globals) and its capacity (U's scr_cap) *)
Definition scr_cellA (i : nat) : Z :=
  match i with O => AddrAU.d_sc_in | 1%nat => AddrAU.d_sc_out | _ => AddrAU.d_sc_dict end.
Definition scr_capA (i : nat) : N := match i with O => SC_IN | 1%nat => SC_OUT | _ => SC_DICT end.

Section StageSiteAo_r2.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  #[local] Abbreviation MINVO := (MemInvAo librep hp AI glob_shzA).

  (** the site's post: back at ra, a0 = |inb|; the invariant at the model's D-state over a V record with the same
      handles and arena head, at the caller's LA / LBL / errv; the model's facts; the staged bytes at D; the writes *)
  Definition stage_postAo (F : actxA) (d : DS) (c : vmc) (LA LBL : list ablk3) (errv : word) (m : mem) (sp D cap : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (r : list Z * DS) (s' : PStateA) (RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (ms' : machine_state) : Prop :=
    let '(inb, d') := r in
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (c' : vmc),
      ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (wz (zlength inb)) a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR' (ret_pc x1) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MINVO F RNG' d' s' m' c' LA LBL errv /\ mv_h c' = mv_h c /\ mv_arena c' = mv_arena c
      /\ dkeepA d d' /\ mfA 0 d d' /\ dinv d'
      /\ zlength inb <= cap /\ Forall (fun b => 0 <= b < 256) inb /\ bytes_at psegs m' D (to_bytes inb)
      /\ presFA AI F (winVA F) m m'
      /\ munch [(V_A F + 16, V_A F + 24); (V_A F + 168, V_A F + 176); (D, D + cap); (sp - STAGE_STACK_A, sp)] m m'
      /\ wmono psegs m m'.

  (** THE STATEMENT: stage_bytes(V, D, cap_i, kind) from an arm whose call sp lies in the arm's stack, D = the pointer
      in scratch buffer i's cell, the invariant opened at LA / LBL / errv; a non-empty program; the call sp leaves 4096
      bytes above ac_lo below the site's stack (11-15 r3) *)
  Definition stage_siteAo_r2_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem)
           (c : vmc) (LA LBL : list ablk3) (errv : word) (i : nat) (D kind sp : Z)
           (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MINVO F RNG d s m c LA LBL errv -> dinv d -> 0 < zlength (d_prog d) ->
      (i < 3)%nat -> rw_cells psegs m (scr_cellA i) [C8 (wz D)] -> 0 <= D < 2^64 ->
      (kind = K_RAW \/ kind = K_ZBUF) ->
      ac_sp F - ARM_STACK_A + 4096 + STAGE_STACK_A <= sp -> sp <= ac_sp F -> sp mod 16 = 0 ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (stageD (St:=PStateA) (ptr:=aptrA) (scr_capA i) kind d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' /\ s' = s
                              /\ stage_postAo F d c LA LBL errv m sp D (Z.of_N (scr_capA i))
                                   x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz D) (wz (Z.of_N (scr_capA i)))
                 (wz kind) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_STAGE) fc None m (seg_rom psegs)).
End StageSiteAo_r2.
