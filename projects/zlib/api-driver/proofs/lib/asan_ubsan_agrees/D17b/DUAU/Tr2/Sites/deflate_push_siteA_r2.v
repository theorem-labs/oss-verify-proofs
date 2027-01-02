(* EDITION 2 (                           ,     republish;            's YES       , event         ): ed.1         's post said
   MemInvAc librep .. d' s m' c with d' the re-filed D-state (n := hn | DEF_USED) and c the OLD V cell record; VmRepA.h_rel
   needs n = h_n e and deflate does not write V, so ed.1 was false whenever hn lacks DEF_USED (a fresh stream's first push).
   ed.2 states the DU twin's split as MemInvAcR d' (below): every MemInvAc conjunct at the old d, librep at d'. The AU hset
   site sites/au/hset_siteA_r2 maps MemInvAcR d' to MemInvAc at d' with V's cell re-filed. Nothing else changed. *)
(*                      (                                   ;              's YES       ; shape sent to                    for
   approval;         R3, R7,    ,     ,    ,    ): AU SITE deflate_push_siteA_r2, the ASan+UBSan (AU) twin of the UBSan site
   sites/du/deflate_push_site_r2.v (mine;       's     republish 9a8517b9, proved), carried to the AU vocabulary D17b/DUAU/Tr2 over
   the FREE librep / hp, in the arm-level form of            's sites/au/deflateParams_siteO_r2 and          's
   sites/au/deflateTune_siteA_r2. Tree path D17b/DUAU/Tr2/Sites/deflate_push_siteA_r2.v, module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflate_push_siteA_r2.
   Use as a Section Hypothesis named deflate_push_siteA_r2 : deflate_push_siteA_r2_stmt librep hp AI glob_shzA.
   THE SITE: deflate(s, flush) called from the inlined arm 10 (OP_DEF_PUSH) at sp = ac_sp F (r2 AU: the jal at
   target_run+0x1df4, ra target_run+0x1df8; a0 = the slot's z_stream word as V holds it, a1 = flushes[fl]) on the stream of a
   K_DEF slot [slot], the cursors as the arm set them (target_run+0x1cd4 .. +0x1dc0: next_in = sc_in, avail_in = the staged
   length, next_out = sc_out, avail_out = cap), the staged input at sc_in.
   11-15 sources: the plain arm-10 proof                       l.815-940 and its UBSan twin                       (ZD2), as the
   DU twin; the 11-15 AU route                      (over the concrete ZdRepA / ZcDeflStmtA) is ONE arm-level site over the free
   librep here, as the DU twin.
   Against the DU twin (each forced by the AU build):
   - MemInvAc (librep hp AI glob_shzA, at the footprint RNG) in and out, actx_siteA / fpA in place of pactx_ok, presFA AI over
     winVA in place of presP, ArmSpecA.dinv, RTlsA.RATP_A, evtF over RNG with a post (the AU sites' form) in place of evt with a
     continuation;
   - the re-filed D-state written out (sd_h / set_nthN), with the 11-15 n: Z.lor hn DEF_USED (the DU twin's     republish);
   - the cursors as zs_curwA (deflateParams_siteO_r2's, over AddrAUo's z_stream offsets);
   - sc_in / sc_out: on AU the scratch statics are separate globals, AddrAU.d_sc_in / d_sc_out (as deflateParams_siteO_r2);
   - the stack room as one premise an arm discharges from MemInvAc (stk_shz0 at ac_sp F over            's
     Zc/ZcDeflStmtA.DEFL_STACK_A, named not redefined; the r2 AU deflate opens a 256-byte frame, `add sp,sp,-256` at deflate+0x0,
     and its call tree needs at most about 8.5 KiB, below), with DPUSH_STACK_A_room. The ASan checks inside deflate on the stream,
     its state and the buffers are the representation's facts (librep, MemInvAc), not premises here.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcDeflStmtA.   (* DEFL_STACK_A *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_DEFLATE_r2 : Z := AddrAU.f_deflate.
(** the stack a deflate call uses below its sp:            's AU port Zc/ZcDeflStmtA.DEFL_STACK_A (        ;                    
    name it, do not redefine it). Checked against the r2 AU listing (                             , error / report paths pruned):
    deflate's deepest static use 4320 bytes (deflate -> deflate_slow -> _tr_flush_block -> build_tree -> the fake-stack and
    memset helpers) plus at most 4223 for build_tree's stack-path fallback, under the constant. *)
(** the room check: arm_stmtA gives the stack below sp only over ARM_STACK_A *)
Lemma DPUSH_STACK_A_room : ZcDeflStmtA.DEFL_STACK_A <= ARM_STACK_A.
Proof. unfold ZcDeflStmtA.DEFL_STACK_A, ARM_STACK_A. lia. Qed.

(** the four cursor cells of the z_stream at [pv] (deflateParams_siteO_r2's zs_curwA: the DU twin's zs_curwR over AddrAUo) *)
Definition zs_curwA (m : mem) (pv : Z) (ni ai no ao : word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (pv + AddrAUo.o_z_stream__next_in) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 ni]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (pv + AddrAUo.o_z_stream__avail_in) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 ai]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (pv + AddrAUo.o_z_stream__next_out) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 no]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (pv + AddrAUo.o_z_stream__avail_out) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 ao].

Section DpushSiteA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** EDITION 2 (   ;            's YES       ): the AU form of the DU twin's split (MemInvPcNL at the old D-state, librep
      at the re-filed one), since AU has no NL form: every MemInvAc conjunct at [d] (V, whose cell record [c] the call does
      not write, so vm_rel's h_rel n = h_n still holds at the old n), and librep at the re-filed [d'] *)
  Definition MemInvAcR (d' : DS) (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA)
      (m : mem) (c : vmc) : Prop :=
    MemInvAc (fun m0 _ ps LA0 LBL0 => librep m0 d' ps LA0 LBL0) hp AI glob_shzA F RNG d s m c.

  (** the post (the DU twin's continuation premises, as a post): back at the arm's return address with sp, gp, tp and the
      callee-saved registers, a0 = rc; the invariant at the re-filed D-state (n := hn | DEF_USED, the same V cell record), dinv
      there, the cursors after the call, the output at sc_out, the sc_in / sc_out cells kept, the arm-level preservation over V *)
  Definition dpush_postA_r2 (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA)
      (m : mem) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state) (hnv : Z) (inb : list Z) (cap flush sin sout : Z)
      (FR : bvmap 5 word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    let '(ds', zr) := DeflateGz.deflate_gm (hd_lookup (zt_heads (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d)) (ds_gzhead ds))
                        ds (mkZCall inb cap z) flush in
    let d' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d)
                   {| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind := K_DEF;
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p := Some (ZO_def (zr_strm zr) ds');
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n := Z.lor hnv DEF_USED |}) in
    let pv := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (pws c) 0 in
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : mem),
      ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
      /\ 0 <= zr_consumed zr <= zlength inb /\ 0 <= zlength (zr_output zr) <= cap
      /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
      /\ MemInvAcR d' F RNG d s m' c   (* ed.2: was MemInvAc .. d' s m' c, false at a fresh stream's first push *)
      /\ dinv d'
      /\ zs_curwA m' pv (Z_to_bv 64 (sin + zr_consumed zr)) (Z_to_bv 64 (zlength inb - zr_consumed zr))
                 (Z_to_bv 64 (sout + zlength (zr_output zr))) (Z_to_bv 64 (cap - zlength (zr_output zr)))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m' sout (to_bytes (zr_output zr))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' AddrAU.d_sc_in [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 sin)]
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' AddrAU.d_sc_out [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 sout)]
      /\ presFA AI F (winVA F) m m'.

  (** THE SITE: deflate(strm = slot's z_stream, flush) from the inlined arm 10 at sp = ac_sp F, the relation at [m] with V's
      cell record [c], slot [slot] a K_DEF stream, the cursors set, the staged input at sc_in *)
  Definition deflate_push_siteA_r2_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
           (slot : N) (z : zstrm) (ds : deflate_state) (hnv : Z) (inb : list Z) (cap flush sin sout : Z)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d s m c -> dinv d ->
      (slot < 16)%N ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty
        = {| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind := K_DEF; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p := Some (ZO_def z ds); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n := hnv |} ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m AddrAU.d_sc_in [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 sin)] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m AddrAU.d_sc_out [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 sout)] ->
      0 <= sin < 2^64 -> 0 <= sout < 2^64 ->   (* the DU twin's     premises *)
      zs_curwA m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (pws c) 0)
               (Z_to_bv 64 sin) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 sout) (Z_to_bv 64 cap) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m sin (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb ->
      zlength inb <= 8192 -> 0 <= cap <= 16384 -> 0 <= flush <= 6 ->
      (* the room below the call sp (an arm has it over ARM_STACK_A in MemInvAc; DPUSH_STACK_A_room) *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m (ac_sp F) ZcDeflStmtA.DEFL_STACK_A ->
      bv_unsigned x1 mod 2 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG
        (dpush_postA_r2 F RNG d s m c slot z ds hnv inb cap flush sin sout FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
                 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (pws c) 0)) (Z_to_bv 64 flush) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_DEFLATE_r2) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
End DpushSiteA.
