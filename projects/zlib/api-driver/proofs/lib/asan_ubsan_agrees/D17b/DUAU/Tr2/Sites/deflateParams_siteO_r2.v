(*                        (                                    ;         R3, R7,    ,     ,    ,    ): AU SITE
   deflateParams_siteO_r2, the ASan+UBSan (AU) twin of the UBSan arm-level site                                   revision 3
   (mine,         ; proved at the DU librepP by          ,         ), carried to the AU vocabulary D17b/DUAU/Tr2 over the FREE
   librep / hp, in the arm-level form of          's sites/au/deflateTune_siteA_r2 and          's sites/au/deflatePending_siteO_r2.
   Tree path D17b/DUAU/Tr2/Sites/deflateParams_siteO_r2.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateParams_siteO_r2.
   Use as a Section Hypothesis named deflateParams_siteO_r2 : deflateParams_siteO_r2_stmt librep hp AI glob_shzA.
   THE SITE: deflateParams(s, level, strategy) called from the inlined arm at sp = ac_sp F (r2 AU arm 4: the jal at
   target_run+0xd34, ra target_run+0xd38; a0 = the slot's z_stream word as V holds it, a1 = level, a2 = strategy) on the stream
   of a K_DEF slot [slot], the cursors as the arm set them (target_run+0xc1c .. +0xd24: next_in = 0, avail_in = 0, next_out =
   sc_out read from the sc_out global's first word, avail_out = out_cap), the three model guards no.
   The 11-15 AU route (Both/DUA/Zd/ZdParamsStmtA.deflateParams_stmtA, over the concrete ZdRepA.srep_defA, ZdDeflRepA.zs_cursorsA,
   the output buffer's slice / shadow facts and the re-file) is ONE arm-level site over the free librep here, as the DU twin.
   Against the DU twin (each forced by the AU build):
   - MemInvAc (librep hp AI glob_shzA, at the footprint RNG) in and out, actx_siteA / fpA in place of pactx_ok, presFA AI over
     winVA in place of presP over winVP, ArmSpecA.dinv, RTlsA.RATP_A, evtF over RNG in place of evt;
   - the re-filed D-state written out (sd_h / set_nthN, as deflateTune_siteA_r2), since LibRepDef_r2.def_slot_set is over the
     plain D-state;
   - the cursors as zs_curwA below: the DU twin's zs_curwR (                     l.44-46) over AddrAUo's z_stream offsets;
   - sc_out: on AU the scratch statics are separate globals, so the cell is AddrAU.d_sc_out (ArmStmtA.scratch_okA), not
     PDSL_STATICS + 16;
   - the stack room as one premise an arm discharges from MemInvAc (stk_shz0 at ac_sp F over PARAMS_STACK_A, the 11-15
     ZdParamsStmtA.v l.78 value 112 + 32768: deflateParams' frame plus deflate(strm, Z_BLOCK)'s ZcDeflStmtA.DEFL_STACK_A; the r2
     AU deflateParams keeps the same 112-byte frame, `add sp,sp,-112` at deflateParams+0x0,                                          ),
     with PARAMS_STACK_A_room. The ASan checks inside deflateParams / deflate on the stream, its blocks and the output buffer are
     the representation's facts (librep, MemInvAc's scratch_okA), not premises here.
   Nothing else differs; nothing is stronger. Statement only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader DeflateGz.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_DEFLATEPARAMS_r2 : Z := AddrAU.f_deflateParams.
(** the stack a deflateParams call uses below its sp (11-15 Both DUA/Zd/ZdParamsStmtA.v l.78: its 112-byte frame plus
    deflate(strm, Z_BLOCK)'s ZcDeflStmtA.DEFL_STACK_A) *)
Definition PARAMS_STACK_A : Z := 112 + 32768.
(** the room check: arm_stmtA gives the stack below sp only over ARM_STACK_A *)
Lemma PARAMS_STACK_A_room : PARAMS_STACK_A <= ARM_STACK_A.
Proof. unfold PARAMS_STACK_A, ARM_STACK_A. lia. Qed.

(** the four cursor cells of the z_stream at [pv] (the DU twin's zs_curwR,                      l.44-46, over AddrAUo) *)
Definition zs_curwA (m : mem) (pv : Z) (ni ai no ao : word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (pv + AddrAUo.o_z_stream__next_in) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 ni]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (pv + AddrAUo.o_z_stream__avail_in) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 ai]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (pv + AddrAUo.o_z_stream__next_out) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 no]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (pv + AddrAUo.o_z_stream__avail_out) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 ao].

Section DparSiteA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** the post (the DU twin's dpar_postO): back at the arm's return address with sp, gp, tp and the callee-saved registers,
      a0 = rc; the invariant at the re-filed D-state (same n, same V cell record), dinv there, the cursors after the call, the
      output at sc_out, the sc_out cell kept, the arm-level preservation over V *)
  Definition dpar_postA_r2 (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA)
      (m : mem) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state) (hnv lvl strat oc sout : Z)
      (FR : bvmap 5 word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    let '(ds', zr) := DeflateGz.deflateParams_pm (hd_lookup (zt_heads (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d)) (ds_gzhead ds))
                        ds (mkZCall [] oc z) lvl strat in
    let d' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d)
                   {| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind := K_DEF; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p := Some (ZO_def (zr_strm zr) ds'); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n := hnv |}) in
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : mem),
      ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
      /\ MemInvAc librep hp AI glob_shzA F RNG d' s m' c
      /\ dinv d'
      /\ zs_curwA m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (pws c) 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
                 (Z_to_bv 64 (sout + zlength (zr_output zr))) (Z_to_bv 64 (oc - zlength (zr_output zr)))
      /\ zlength (zr_output zr) <= oc /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m' sout (to_bytes (zr_output zr))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' AddrAU.d_sc_out [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 sout)]
      /\ presFA AI F (winVA F) m m'.

  (** THE SITE: deflateParams(strm = slot's z_stream, level, strategy) from an inlined arm at sp = ac_sp F, the relation at
      [m] with V's cell record [c], slot [slot] a K_DEF stream, the cursors set, the three guards no *)
  Definition deflateParams_siteO_r2_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
           (slot : N) (z : zstrm) (ds : deflate_state) (hnv lvl strat oc sout : Z)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d s m c -> dinv d ->
      (slot < 16)%N ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty
        = {| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind := K_DEF; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p := Some (ZO_def z ds); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n := hnv |} ->
      Z.land hnv DEF_USED <> 0 ->   (* the DU twin's revision 3 (   ) *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m AddrAU.d_sc_out [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 sout)] ->
      zs_curwA m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (pws c) 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 sout) (Z_to_bv 64 oc) ->
      0 <= sout < 2^64 ->   (* the DU twin's revision 2 (   ) *)
      0 <= oc <= 16384 -> -1 <= lvl <= 9 -> 0 <= strat <= 4 ->
      ZArmsD.dslp_params_d2 ds lvl strat = false ->
      (ZArmsD.dslp_params_flush ds lvl strat = false
       \/ ZArmsD.dslp_deflate_bad (hd_lookup (zt_heads (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d)) (ds_gzhead ds)) ds 0 oc Z_BLOCK = false) ->
      ZArmsD.dslp_params_c1 ds lvl strat = false ->
      (* the room below the call sp (an arm has it over ARM_STACK_A in MemInvAc; PARAMS_STACK_A_room) *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m (ac_sp F) PARAMS_STACK_A ->
      bv_unsigned x1 mod 2 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG
        (dpar_postA_r2 F RNG d s m c slot z ds hnv lvl strat oc sout FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
                 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (pws c) 0)) (Z_to_bv 64 lvl) (Z_to_bv 64 strat) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_DEFLATEPARAMS_r2) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
End DparSiteA.
