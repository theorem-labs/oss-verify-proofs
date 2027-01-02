(*                         (                      , re-taken by      from          ;             ): D17b/DUA/Tr2/Sp/A_wisiteS.v =
          's D17b/DUA/Sp/A_wisiteS.v (        , replay-free) relabelled to the r2 ASan pin          by           's              
   (my trmap) +             ; NO other edit: statement only (want_inf_siteA_stmt, wiA_postA, want_infA, WI_STACK_A), names kept.
   The relabel flagged AddrA.f_fa_zalloc_hook + 0x5c (CHANGED-FN: the hook's callee was renamed,                      ->
   tramp_alloc_raw_malloc). Checked on the r2 code: the hook's malloc call is still `jal` at fa_zalloc_hook+0x58, so its return
   address stays fa_zalloc_hook+0x5c, the same trace [AMALLOC_PC; f_fa_zalloc_hook + 0x5c] as r2 ArmStmtA.ATRACES_A (l.456) and
   Zi/A_hookStmt.A_HOOK_MRA. The 11-15 header follows. *)
(* s5 (      ,                 ),             Orig/ EDITION r0 over the mover's twin                                  (kept beside as .source), IN THE
   CONTRACT ROUND (ArmStmtA r4: the conjunct is `ac_sp F - 32 <= al_top (ac_L F)`;             's rulings on the site
   texts): the statement gains ONE premise after the frame's equation,
   `sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32`: the hn slot lies below the frame's last 32 bytes (the site
   stores to the slot through fpA's first clause, which ends at al_top; `sp <= ac_sp F - 32` follows from it).
   A caller closes it from where its sp and the slot stand (the slot is the frame word 568 of 704). Nothing else
   differs. By                             (set A), then ONE HAND CHANGE: the premise's form (the tool wrote
   `sp <= ac_sp F - 32`, which the build t1v showed too weak at the slot's store). *)
(* reloc14 09951f5addd68fde174fe25fec4511eb *)
(* pc-inflate (           the want_inf site (WI_TAIL), the statement filed before its walk, aligned with        's
   A_wdsiteS.want_def_siteA_stmt         ; r0 STATEMENT           , over ArmStmtA r12): the ASan twin of
   DU/Sp/U_wantinf's want_inf_site: an arm calls want_inf(V, hn), the model's ZArmsGen.want_inf over the ASan allocator.
   On ASan want_inf ([a1115], 764 bytes, asanB/A-want_inf.s) is a real function with a 64-byte frame:
   dsl_hget(V, K_INF, &n) (the hget site); found -> *hn = n when hn != NULL (the store behind its shadow check);
   else dsl_zalloc(V, 112) (the zalloc site), the stream's hooks, two inlined dsl_u8 choices (base 8 + byte & 7, mode
   byte mod 5), inflateInit2_ ([a1115], pc-inflate's ASan pieces), dsl_note (      's note site), on Z_OK
   dsl_hput(V, K_INF, s, n) (the hput site), then *hn = n when hn != NULL.
   It is A_wdsiteS line for line, with:
   - the model ZArmsGen.want_inf over (amallocD RESV, afreeD, psa_so, set_so_psa), the instance zlib_targetDA uses;
   - the result an infh (K_INF, ZO_inf z st) in place of a defh;
   - mfA 1 (U's want_inf_site has mf 1: one note, the hget's and the two choices' reads);
   - WI_STACK_A: want_inf's own frame (64), dsl_hput's 64 and a destructor (A_ksiteS's budget).
   r1 (      , while writing the proof): + the note site's two FrameOccA.sm_free premises (A_nsiteS takes them; an arm
   has them by push_sm_freeA) and the zalloc hook's malloc trace in al_U (A_hookStmt's premise, reached through
   inflateInit2_; dropped again if ArmStmtA's actx_siteA takes it).        's A_wdsiteS needs the same three.
   r1 also: the hn slot's offset is a multiple of 8 (Z.of_nat (cells_size flo) mod 8 = 0), for the word store and its
   one-byte shadow check (on ASan the slot is at sp + 112).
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

Definition A_WANT_INF : Z := AddrA.f_want_inf.
(** want_inf's own frame (64) and the deepest call below it: dsl_hput (64) and a destructor (A_ksiteS's budget) *)
Definition WI_STACK_A : Z := 64 + 64 + KILL_STACK_A.

Section WisiteS.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** THE instance of want_inf on ASan (zlib_targetDA's allocator and stdout) *)
  Definition want_infA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj (option ZArmsGen.infh) :=
    @ZArmsGen.want_inf PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa.

  (** the site's post: back at the arm's return address with its sp, gp, tp and callee-saved registers, a0 = the stream
      (0 when none); the invariant closed at the model's D-state; the arm's frame with the hn slot as want_inf left it;
      the arm-level preservation; the model frame; the caller's blocks and the entry arena kept writable; and U's
      result clause *)
  Definition wiA_postA (F : actxA) (d : DS) (m : mem) (LA : list ablk3) (sp hn : Z) (flo fhi : list cell) (hv0 : word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      : option ZArmsGen.infh * DS -> PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' => let '(w, d') := r in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (c' : vmc)
             (pv : Z) (hv' : word),
        ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (wz pv) a1 a2 a3 a4 a5 a6 a7
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR' (ret_pc x1) fc' None m' (seg_rom psegs)
        /\ frm0 fc' /\ MemInvAc librep hp AI glob_shzA F RNG' d' s' m' c'
        /\ rw_cells psegs m' sp (flo ++ C8 hv' :: fhi)
        /\ presFA AI F (winVA F) m m' /\ dinv d' /\ mfA 1 d d'
        /\ (forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
              wview psegs m' (wa a) <> None)
        /\ match w with
           | None => pv = 0 /\ (hn = 0 -> hv' = hv0)
           | Some (slot, hnv, z, st) =>
               0 < pv < 2^64 /\ (slot < 16)%N /\ 0 <= hnv < 2^64
               /\ nthN slot (d_h d') h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hnv |}
               /\ nthN slot (pws c') 0 = pv
               /\ hv' = (if hn =? 0 then hv0 else wz hnv)
           end.

  Definition want_inf_siteA_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem)
           (c : vmc) (LA LBL : list ablk3) (errv : word) (hn sp : Z) (flo fhi : list cell) (hv0 : word)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> dinv d ->
      (* r1: the note site's two free fake-frame slots (dsl_note: class 0, dsl_vnote_v: class 3; the arm has them by
         ArmStmtA.push_sm_freeA), and the zalloc hook's malloc trace (A_hookStmt), which inflateInit2_ reaches *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_fa_zalloc_hook + 0x5c]
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U (ac_L F)) ->
      0 < zlength (d_prog d) -> arm_room d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      (* the arm's frame: its cells at sp, up to target_run's sp, the hn slot among them; room below for want_inf *)
      rw_cells psegs m sp (flo ++ C8 hv0 :: fhi) -> sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) = ac_sp F -> sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32 ->
      sp mod 16 = 0 -> ac_sp F - ARM_STACK_A + WI_STACK_A <= sp ->
      (hn = 0 \/ hn = sp + Z.of_nat (cells_size flo)) ->
      (* r1: the slot is a word: want_inf's `sd s3,0(s0)` and its one-byte shadow check *)
      Z.of_nat (cells_size flo) mod 8 = 0 ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (want_infA d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ wiA_postA F d m LA sp hn flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz hn) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_WANT_INF) fc None m (seg_rom psegs)).
End WisiteS.
