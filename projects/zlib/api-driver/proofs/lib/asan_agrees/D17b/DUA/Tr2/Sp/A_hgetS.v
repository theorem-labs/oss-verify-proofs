(*                      (             , api r2         , ASan pin         , lps         ): the r2 edition of the 11-15        
   D17b/DUA/Sp/A_hgetS.v (      's Orig r0 edition, replay-free): THE STATEMENT ONLY, re-pointed to the r2 vocabulary
   (D17b/DUA/Tr2: ArmStmtA, RTlsA, AsanW, D6A; D17b/DUA/Tr2/Sp: A_minvA, A_ksiteS, A_hgetA). The text of the statement is
   the 11-15 one, unchanged in meaning. 11-15 header follows.
   s5 (      ,                 ),             Orig/ EDITION r0 ... IN THE CONTRACT ROUND (ArmStmtA r4: the conjunct is
   `ac_sp F - 32 <= al_top (ac_L F)`): the statement gains the premise `sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32`
   (the out slot lies below the frame's last 32 bytes). A caller closes the premise by `lia` from where its sp stands.
           (ASan arm 27 [mutate]): the hget site: an arm calls dsl_hget(V, kind, &n) itself, the model's
   DslPrimD.dsl_hget Lz kind. On a hit the slot, its entry (kind [kind]) and its word, the out slot holding the entry's n;
   on a miss a0 = 0 and the out slot as it was. dsl_hget reads one operand byte (V's pc, mfA 1) and writes only its
   16-byte frame, V's pc word and the out slot. r2 (       ): the room below sp is 4096 + HG_STACK_A above the arm
   stack's floor. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hgetA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** dsl_hget's own frame (A_hgetA: 16 bytes, no call on the good paths) *)
Definition HG_STACK_A : Z := 16.

Section HgetS.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** the site's post: back at the arm's return address with its sp, gp, tp and callee-saved registers, a0 = the
      payload's word (0 on a miss); the invariant closed at the model's D-state; the arm's frame with the out slot as
      dsl_hget left it; the arm-level preservation; the model frame; the handles, the words and the arena kept; the
      model's result *)
  Definition hgA_postA (F : actxA) (d : DS) (m : mem) (c : vmc) (sp : Z) (kind : Z) (flo fhi : list cell) (hv0 : word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      : option (N * handle zobj) * DS -> PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' => let '(g, d') := r in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (c' : vmc)
             (pv : Z) (hv' : word),
        ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (wz pv) a1 a2 a3 a4 a5 a6 a7
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR' (ret_pc x1) fc' None m' (seg_rom psegs)
        /\ frm0 fc' /\ MemInvAc librep hp AI glob_shzA F RNG' d' s' m' c'
        /\ rw_cells psegs m' sp (flo ++ C8 hv' :: fhi)
        /\ presFA AI F (winVA F) m m' /\ dinv d' /\ mfA 1 d d'
        /\ d_h d' = d_h d /\ pws c' = pws c /\ mv_arena c' = mv_arena c /\ d_arena d' = d_arena d
        /\ match g with
           | None => pv = 0 /\ hv' = hv0
           | Some (slot, e) =>
               0 < pv < 2^64 /\ (slot < 16)%N /\ nthN slot (d_h d') h_empty = e /\ h_kind e = kind
               /\ nthN slot (pws c') 0 = pv /\ 0 <= h_n e < 2^64 /\ hv' = wz (h_n e)
           end.

  Definition hget_siteA_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem)
           (c : vmc) (LA LBL : list ablk3) (errv : word) (kind sp : Z) (flo fhi : list cell) (hv0 : word)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> dinv d ->
      (* r1 (         's FIT       ): a live kind (K_RAW .. K_INF), so a hit's payload is a library object, pv <> 0 *)
      0 < zlength (d_prog d) -> 1 <= kind <= 4 ->
      (* the arm's frame: its cells at sp, up to target_run's sp, the out slot among them; room below for dsl_hget *)
      rw_cells psegs m sp (flo ++ C8 hv0 :: fhi) -> sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) = ac_sp F -> sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32 ->
      sp mod 16 = 0 -> ac_sp F - ARM_STACK_A + 4096 + HG_STACK_A <= sp -> Z.of_nat (cells_size flo) mod 8 = 0 ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (DslPrimD.dsl_hget DslZlib.Lz kind d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le RNG RNG'
           /\ hgA_postA F d m c sp kind flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz kind)
                 (wz (sp + Z.of_nat (cells_size flo))) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_hgetA.A_DSL_HGET) fc None m (seg_rom psegs)).
End HgetS.
