(*                      (              ,             ; api r2         , ASan pin         , lps         ): D17b/DUA/Tr2/Sp/A_rsiteS.v
   = the 11-15 D17b/DUA/Sp/A_rsiteS.v (       , replay-free by grep -c) through           's                     (log empty: no
   literal to map) and                    (14 From lines, 5 qualified names), then this header and one comment word (s16 ->
   r2). Statement only; its post is A_nsiteS.note_postA (        's r2 A_nsiteS         ).
   CHECKED ON THE r2 ASan PIN (                       asan dsl_report 0x0 0x400): dsl_report keeps a 16-byte frame
   (add sp,sp,-16 at + 0x0), hashes p behind its shadow check (the one report call __asan_report_load1 at + 0x78), pops
   the frame (+ 0x90) and tail-jumps to dsl_note (+ 0x94): the shape this statement describes. *)
(* s5 (      ,                 ),             Orig/ EDITION r0 over the mover's twin                                 , IN THE
   CONTRACT ROUND (ArmStmtA r4: the conjunct is `ac_sp F - 32 <= al_top (ac_L F)`;             's rulings on the site
   texts): the premise `sp <= ac_sp F` is `sp <= ac_sp F - 32`. A caller closes the premise by `lia` from where its sp stands (at or below
   ac_s1 F = ac_sp F - 704). Nothing else differs. By                               *)
(*         (the ASan report site;                dsl_report is a hash and a tail call to dsl_note, so its site is a
   wrapper over       's A_nsiteS; SHARED-SITES row "report site (ASan)"; r0 STATEMENT           , for          's fit
   before its proof): report_siteA_stmt, an arm's call dsl_report(V, what, rc, p, n) from inside dsl_step's frame, the
   ASan twin of                               dsl_report keeps a 16-byte frame, hashes p[0..n) (FNV-1a 64, each byte
   behind its shadow check) and tail-calls dsl_note(V, "%s rc=%d n=%lu h=%016llx\n", what, rc, n, h) from the CALLER's
   sp, so the post is A_nsiteS.note_postA at the report's line, against the memory at dsl_report's entry.
   What differs from U:
   - what is a row of PenvA's table (A_nsiteS.strs_hasA), as the note site takes its %s arguments; at most 64 bytes, so
     the line fits the note's 239;
   - p's bytes carry their shadow facts (shz: the last granule may be partial) and their footprint, and lie below the
     run's floor or at or above the call's sp (dsl_report's frame is the 16 bytes below sp);
   - the stack premise is the note's: dsl_report's 16-byte frame is popped before the tail jump (r1,                 ).
   r1: the +16 dropped from the stack premise (         's optional simplification; the deepest point is NOTE_STACK_A).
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_nsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).

(** dsl_report's entry on the r2 ASan pin *)
Definition A_DSL_REPORT : Z := AddrA.f_dsl_report.

Section RsiteS.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  #[local] Abbreviation MINVC := (MemInvAc librep hp AI glob_shzA).

  Definition report_siteA_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem)
           (c : vmc) (what p : list Z) (W P rv sp : Z) (rcw : word)
           (x1 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MINVC F RNG d s m c ->
      (* a free fake frame of each class the note takes (dsl_note: 0, dsl_vnote_v: 3) *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
      (* the call's sp: the note's stack inside MemInvAc's zero-shadow window (dsl_report's 16 bytes are popped first) *)
      ac_sp F - ARM_STACK_A + NOTE_STACK_A <= sp -> sp <= ac_sp F - 32 -> sp mod 16 = 0 ->
      (* what: a table row of at most 64 bytes; rc as dsl_report's int *)
      strs_hasA W what = true -> zlength what <= 64 -> -2^31 <= rv < 2^31 -> bv_unsigned rcw mod 2^32 = rv mod 2^32 ->
      (* p: its bytes, their shadow facts and footprint, below the run's floor or at or above sp *)
      Forall (fun b => 0 <= b < 256) p -> u8ro psegs m P (to_bytes p) -> shz psegs m P (zlength p) ->
      0 <= P -> P + zlength p + 16 <= 2^47 -> (P + zlength p <= ac_lo F \/ sp <= P) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG P (zlength p) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of P) (Z.of_nat (nshz P (zlength p))) ->
      d_out_bytes d + 239 < 2^63 -> frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (zreport psa_so set_so_psa what rv p d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ note_postA librep hp AI glob_shzA F d c (report_line what rv p) m sp
                x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz W) rcw (wz P) (wz (zlength p))
                 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_DSL_REPORT) fc None m (seg_rom psegs)).
End RsiteS.
