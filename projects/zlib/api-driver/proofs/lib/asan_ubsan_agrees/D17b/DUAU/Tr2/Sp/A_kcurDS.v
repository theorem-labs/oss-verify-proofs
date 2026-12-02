(*                      (                    ; the                via            ;                                home and
   name of the ASan text kept,    ): the AU KIT D17b/DUAU/Tr2/Sp/A_kcurDS.v = the RELABEL (                         
                ) of            's placed ASan r2                            (md5         ; 0 replay lines), statement only
   (keep_cur_defA_stmt: keep, then the arm's clears of the deflate stream's four cursors; the K_DEF twin of
   A_kcurS.keep_cur_infA_stmt; its post A_kcurS.keep_curA_postA, cited), with ONE STATEMENT CHANGE, VOCAB-DRIVEN (not a
   value), the same one the AU A_kcurS made: the premise `sp <= ac_sp F - 32` is `sp <= ac_sp F`. On the AU, frame way (B),
   the arms run at sp = ac_s1 F = ac_sp F (AU arm 10 calls keep at target_run+0x1ec8 with sp unchanged,          
         ); the ASan -32 came from arms running below s1 on way (A). Nothing else differs. Its proof: the sibling
   D17b/DUAU/Tr2/Sp/A_kcurDA.v (keep_cur_defA). The ASan headers follow. *)
(*                               (                     ;              row A_kcurDS): the r2 ASan text of         D17b/DUA/Sp/A_kcurDS.v at D17b/DUA/Tr2/Sp/A_kcurDS.v, made by           's                     (no address to relabel) and                    (From lines and qualified names re-pointed to D17b/DUA/Tr2/...); every other text word for word. Statement only. *)
(* s5 (      ,                 ),             Orig/ EDITION r0 over the mover's twin                                  (kept beside as .source), IN THE
   CONTRACT ROUND (ArmStmtA r4: the conjunct is `ac_sp F - 32 <= al_top (ac_L F)`;             's rulings on the site
   texts): the statement gains the premise `sp <= ac_sp F - 32` after the frame's equation. A caller closes the premise by `lia` from where its sp stands (at or below
   ac_s1 F = ac_sp F - 704). Nothing else differs. By                               *)
(*        (ASan arm 10 [def_push], r0 STATEMENT           ): keep(V, K_ZBUF, sc_out, produced) followed by the arm's
   clears of the stream's four cursors, for a DEFLATE slot: the K_DEF twin of        's A_kcurS.keep_cur_infA_stmt
   (arm 20), the ASan form of U's A10_push KEEP_CUR. dsl.c clears s->next_in .. s->avail_out after keep, but keep's
   dsl_hput may kill the slot's own stream, so the arm cannot re-file the slot after keep: the site states the clears.
   It is keep_cur_infA_stmt word for word with the slot's stream a deflate stream (h_kind K_DEF, ZO_def z ds); the post
   is A_kcurS.keep_curA_postA, cited (it names no stream kind). Statement only. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_kcurS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Section KcurDS.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** keep_siteA_stmt with the slot's deflate stream at pv *)
  Definition keep_cur_defA_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem)
           (c : vmc) (LA LBL : list ablk3) (errv : word) (kind : Z) (bs : list Z) (psrc : Z) (bsrc : ablk3)
           (sp : Z) (frame : list cell) (slot : N) (z : zstrm) (ds : deflate_state) (hn pv : Z)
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
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
      nthN slot (pws c) 0 = pv ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (@keepD PStateA aptrA (amallocD RESV) afreeD kind bs d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ A_kcurS.keep_curA_postA librep hp AI glob_shzA F d m LA sp frame pv
                x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz kind) (wz psrc) (wz (zlength bs))
                 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_KEEP) fc None m (seg_rom psegs)).
End KcurDS.
