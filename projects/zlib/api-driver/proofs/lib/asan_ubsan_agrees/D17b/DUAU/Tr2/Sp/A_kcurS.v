(*                      (                     ;                   ; api r2         , lps         ): the AU KIT
                              = the RELABEL (                                      ) of            's placed ASan r2
   D17b/DUA/Tr2/Sp/A_kcurS.v (md5         ; 0 replay lines), statement only (keep_cur_infA_stmt: keep, then the arm's
   clears of the stream's four cursors), with ONE STATEMENT CHANGE, VOCAB-DRIVEN (not a value): the premise
   `sp <= ac_sp F - 32` is `sp <= ac_sp F`. On the AU, frame way (B), the arms run at sp = ac_s1 F = ac_sp F and every
   callee frame lies in [ac_lo F, ac_sp F); the ASan -32 came from arms running below s1 on way (A). The arm AU_A20 calls
   keep at sp = ac_sp F (walk2 +0x1850) with an empty frame. ROOTS-CHANGES line. Nothing else differs. Its proof (from
   A_ksiteS.keep_siteA_stmt plus the clears) is open: a composition obligation (                  ), as in the ASan row.
   The ASan headers follow. *)
(*                               (                    ;              row A_kcurS): the r2 ASan text of         D17b/DUA/Sp/A_kcurS.v at D17b/DUA/Tr2/Sp/A_kcurS.v, made by           's                     (no address to relabel) and                    (From lines and qualified names re-pointed to D17b/DUA/Tr2/...); every other text word for word. Statement only. *)
(* s5 (      ,                 ),             Orig/ EDITION r0 over the mover's twin                                  (kept beside as .source), IN THE
   CONTRACT ROUND (ArmStmtA r4: the conjunct is `ac_sp F - 32 <= al_top (ac_L F)`;             's rulings on the site
   texts): the statement gains the premise `sp <= ac_sp F - 32` after the frame's equation. A caller closes the premise by `lia` from where its sp stands (at or below
   ac_s1 F = ac_sp F - 704). Nothing else differs. By                               *)
(*         (ASan arm 20 [inf_push], r0 STATEMENT           ): keep(V, K_RAW, sc_out, produced) followed by the arm's
   clears of the stream's four cursors, the ASan twin of U_infpush's KEEP_CUR_INF (U's keepA_postI). dsl.c clears
   s->next_in .. s->avail_out after keep, but keep's dsl_hput may kill the slot's own stream, so the arm cannot re-file
   the slot after keep: the site states the clears itself.
   It is A_ksiteS.keep_siteA_stmt (         's, word for word in its premises) plus the slot (an inflate stream at pv),
   and its post is keepA_postA plus:
   - the four cursor cells of the z_stream at pv are still there (any values), with their shadow bytes 0 (the z_stream
     lies in the library arena, which keep never frees or reuses);
   - for any m'' that differs from m' only by stores into the cursors (U's zs_curw form, all four written 0), the
     invariant holds at m'' with the same D-state and V record, and the arm-level preservation still holds from m.
   - (        proposal, release path           ) the z_stream's 112 bytes and its 14 shadow bytes are in the footprint
     after keep: the footprint step is AFpZone.fpk, so the arm's clears cannot carry them across it.
   Statement only. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA A_ksiteS LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Section KcurS.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** keepA_postA, and the clears the arm makes after it (U's keepA_postI) *)
  Definition keep_curA_postA (F : actxA) (d : DS) (m : mem) (LA : list ablk3) (sp : Z) (frame : list cell) (pv : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      : unit * DS -> PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' =>
      exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (c' : vmc),
        ms' = MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR' (ret_pc x1) fc' None m' (seg_rom psegs)
        /\ frm0 fc' /\ MemInvAc librep hp AI glob_shzA F RNG' (snd r) s' m' c' /\ rw_cells psegs m' sp frame
        /\ presFA AI F (winVA F) m m' /\ dinv (snd r) /\ mfA 0 d (snd r)
        /\ (forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
              wview psegs m' (wa a) <> None)
        (* the cursors, still there, and their shadow *)
        /\ (exists ni ai no ao : word, zs_curwA m' pv ni ai no ao)
        /\ (forall k, 0 <= k < 5 -> u8ro psegs m' (Z.shiftr (pv + 8 * k) 3 + SHB) [Z_to_bv 8 0])
        (* the z_stream and its shadow in the footprint after keep (keep may free; the stream's block is still listed) *)
        /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG' pv 112
            /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG' (Z.shiftr pv 3 + SHB) 14)
        (* the arm's clears *)
        /\ (forall m'', munch [(pv, pv + 12); (pv + 24, pv + 36)] m' m'' -> wmono psegs m' m'' -> mem_inv psegs m'' ->
              zs_curwA m'' pv (wz 0) (wz 0) (wz 0) (wz 0) ->
              MemInvAc librep hp AI glob_shzA F RNG' (snd r) s' m'' c' /\ presFA AI F (winVA F) m m'').

  (** keep_siteA_stmt with the slot's inflate stream at pv *)
  Definition keep_cur_infA_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem)
           (c : vmc) (LA LBL : list ablk3) (errv : word) (kind : Z) (bs : list Z) (psrc : Z) (bsrc : ablk3)
           (sp : Z) (frame : list cell) (slot : N) (z : zstrm) (ist : inflate_state) (hn pv : Z)
           (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> dinv d ->
      0 < zlength (d_prog d) -> d_pc d <= d_fe d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F -> sp <= ac_sp F -> sp mod 16 = 0 ->
      ac_sp F - ARM_STACK_A + KILL_STACK_A + 64 + 48 <= sp ->
      (kind = K_RAW \/ kind = K_ZBUF) -> Forall (fun b => 0 <= b < 256) bs -> zlength bs < 2^63 ->
      bytes_at psegs m psrc (to_bytes bs) -> In bsrc (ac_lb F ++ LA ++ LBL) ->
      ab3_addr bsrc + 16 <= psrc -> psrc + zlength bs <= ab3_addr bsrc + ab3_size bsrc ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      (* the slot's stream *)
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hn |} ->
      nthN slot (pws c) 0 = pv ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (@keepD PStateA aptrA (amallocD RESV) afreeD kind bs d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ keep_curA_postA F d m LA sp frame pv x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz kind) (wz psrc) (wz (zlength bs))
                 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_KEEP) fc None m (seg_rom psegs)).
End KcurS.
