(*                      r2 PORT (               ):         D17b/DUA/Sp/A_wdsiteS.v through           's               and
               ; statement unchanged. Relabel log row CHANGED-FN fa_zalloc_hook+0x5c, checked by hand: the r2 ASan pin's
   fa_zalloc_hook and the 11-15 one differ only in pc-relative data displacements and the callee names (     -> tramp_);
   both call tramp_alloc_raw_malloc /                      at +0x58, so the trace's return address stays
   AddrA.f_fa_zalloc_hook + 0x5c. The e11 module-path rewrite D17b/DUA/Zd -> D17b/DUA/Tr2/Zd is applied (A_d2wStmt).
   STATEMENT UNCHANGED from 11-15: want_def_siteA_stmt, wdA_postA, want_defA and WD_STACK_A word for word (the register
   file is the 11-15 one: a0 = V_A F, a1 = hn, sp at or below ac_sp F - 32 by the out-slot premise). *)
(* s5 (      ,                 ),             Orig/ EDITION r0 over the mover's twin                                  (kept beside as .source), IN THE
   CONTRACT ROUND (ArmStmtA r4: the conjunct is `ac_sp F - 32 <= al_top (ac_L F)`;             's rulings on the site
   texts): the statement gains the premise `sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32` after the frame's equation (the out slot lies below the frame's last 32 bytes); ITS PROOF TEXT A_wdsiteA HAS NO PRODUCT IN MY TREE AND IS NOT TOUCHED: this edition is not checked by a build of that proof. A caller closes the premise by `lia` from where its sp stands (at or below
   ac_s1 F = ac_sp F - 704). Nothing else differs. By                               *)
(* reloc14 fedc485c2b9dd2880cab750acfd491a8 *)
(*         (ASan arms,           /        item 1: the statement filed before its walk; r0 STATEMENT           , over
   ArmStmtA r12): the ASan twin of                's want_def_siteA: an arm calls want_def(V, hn), the model's
   ZArmsGen.want_def over the ASan allocator. On ASan want_def ([a1115], 1240 bytes) is a real function with a 96-byte
   frame: dsl_hget(V, K_DEF, &n) (the hget site); found -> *hn = n when hn != NULL (the store behind its shadow check);
   else dsl_zalloc(V, 112) (the zalloc site), the stream's hooks, five inlined dsl_u8 choices, deflateInit2_
   (            's ASan contract), dsl_note (      's note site), on Z_OK dsl_hput(V, K_DEF, s, n) (the hput site).
   What differs from U, as A_ksiteS.keep_siteA_stmt differs from A_keepS:
   - the footprint form (D6A/ImplA.implMDA over RNG, fp_le RNG RNG' in the post);
   - the arm hands over its OPENED invariant (A_minvA.MemInvAo, LA LBL errv named) and gets MemInvAc back;
   - the model is ZArmsGen.want_def over (amallocD RESV, afreeD, psa_so, set_so_psa), the instance zlib_targetDA uses;
   - the frame: the arm's cells at sp (dsl_step's real frame) with the hn slot among them, as U's (CB 96 fa :: C8 w96 ::
     frest) but at any offset (on ASan the slot is at s1 + 112 = sp + 112); hn = 0 or the slot's address;
   - the budgets: arm_room d (U: d_alloc_n d + ZD_TICKS < 2^31, d_out_bytes d + 239 < 2^63);
   - the post adds presFA over winVA and keep_siteA's writability clause over the caller's blocks and the entry arena;
     mfA 6 as U's mf 6 (five choices and the hget's slot choice).
   r1 (      ;                  item 1, as pc-inflate's A_wisiteS r1): + the note site's two FrameOccA.sm_free premises
   (A_nsiteS takes them; an arm has them by push_sm_freeA) and the zalloc hook's malloc trace in al_U, which
   deflateInit2_ reaches (dropped again when ArmStmtA r13's actx_siteA lists it).
   r2 (      , while writing the proof): + free's traces from deflateEnd's five ZFREE sites (A_d2wStmt.D2W_FREE_RAS),
   which deflateInit2_'s failure tail records (A_d2wStmt's premise; dropped again when ArmStmtA r13 lists them).
   Statement only. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_d2wStmt.   (* e11 repath: D17b/DUA/Zd -> D17b/DUA/Tr2/Zd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_WANT_DEF : Z := AddrA.f_want_def.
(** want_def's own frame (96) and the deepest call below it: dsl_hput (64) and a destructor (A_ksiteS's budget) *)
Definition WD_STACK_A : Z := 96 + 64 + KILL_STACK_A.

Section WdsiteS.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** THE instance of want_def on ASan (zlib_targetDA's allocator and stdout) *)
  Definition want_defA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj (option ZArmsGen.defh) :=
    @ZArmsGen.want_def PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa.

  (** the site's post: back at the arm's return address with its sp, gp, tp and callee-saved registers, a0 = the stream
      (0 when none); the invariant closed at the model's D-state; the arm's frame with the hn slot as want_def left it;
      the arm-level preservation; the model frame; the caller's blocks and the entry arena kept writable; and U's
      result clause *)
  Definition wdA_postA (F : actxA) (d : DS) (m : mem) (LA : list ablk3) (sp hn : Z) (flo fhi : list cell) (hv0 : word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      : option ZArmsGen.defh * DS -> PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' => let '(w, d') := r in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (c' : vmc)
             (pv : Z) (hv' : word),
        ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (wz pv) a1 a2 a3 a4 a5 a6 a7
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR' (ret_pc x1) fc' None m' (seg_rom psegs)
        /\ frm0 fc' /\ MemInvAc librep hp AI glob_shzA F RNG' d' s' m' c'
        /\ rw_cells psegs m' sp (flo ++ C8 hv' :: fhi)
        /\ presFA AI F (winVA F) m m' /\ dinv d' /\ mfA 6 d d'
        /\ (forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
              wview psegs m' (wa a) <> None)
        /\ match w with
           | None => pv = 0 /\ (hn = 0 -> hv' = hv0)
           | Some (slot, hnv, z, ds) =>
               0 < pv < 2^64 /\ (slot < 16)%N /\ 0 <= hnv < 2^64
               /\ nthN slot (d_h d') h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}
               /\ nthN slot (pws c') 0 = pv
               /\ hv' = (if hn =? 0 then hv0 else wz hnv)
           end.

  Definition want_def_siteA_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem)
           (c : vmc) (LA LBL : list ablk3) (errv : word) (hn sp : Z) (flo fhi : list cell) (hv0 : word)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> dinv d ->
      (* r1: the note site's two free fake-frame slots (dsl_note: class 0, dsl_vnote_v: class 3; the arm has them by
         ArmStmtA.push_sm_freeA), and the zalloc hook's malloc trace (A_hookStmt), which deflateInit2_ reaches *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_fa_zalloc_hook + 0x5c]
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U (ac_L F)) ->
      (* r2: free's traces on deflateInit2_'s failure tail (deflateEnd's ZFREE sites) *)
      Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; r]
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U (ac_L F)))
             OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_d2wStmt.D2W_FREE_RAS ->
      0 < zlength (d_prog d) -> arm_room d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      (* the arm's frame: its cells at sp, up to target_run's sp, the hn slot among them; room below for want_def *)
      rw_cells psegs m sp (flo ++ C8 hv0 :: fhi) -> sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) = ac_sp F -> sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32 ->
      sp mod 16 = 0 -> ac_sp F - ARM_STACK_A + WD_STACK_A <= sp ->
      (hn = 0 \/ hn = sp + Z.of_nat (cells_size flo)) ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (want_defA d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ wdA_postA F d m LA sp hn flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz hn) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_WANT_DEF) fc None m (seg_rom psegs)).
End WdsiteS.
