(*                     (claim               ,                 ;         R3 /    ): THE r2 PORT of the ASan note site
   statement, D17b/DUA/Tr2/Sp/A_nsiteS.v, from           's relabel/e6 text (        ) = the 11-15         D17b/DUA/Sp/A_nsiteS.v
   relabelled and repathed to the r2 ASan vocabulary (D17b/DUA/Tr2). ONE change of mine: U_vnote is the DU Tr2 port
   (D17b/DU/Tr2/Sp/U_vnote, same names vnote_vmc / vnote_emitted; the 11-15 D17b/DU/Sp/U_vnote is image-bound and not used).
   The r2 facts the statement fixes, checked on the r2 ASan pin          (symbol + offset): dsl_note keeps its shape
   (add sp,sp,-128 at dsl_note+0x0, realigned to 32 at +0x2c, its fake frame by __asan_stack_malloc_0 at +0x74, dsl_vnote_v
   called at +0x118); dsl_vnote_v likewise (128 realigned to 32, __asan_stack_malloc_3 at +0x74, the vsnprintf / fwrite
   wrappers at +0x1a4 / +0x2a4). So the fake classes 0 and 3 and NOTE_STACK_A = 20480 (2 x (128 + 32) + vsnprintf's 16384
   and fwrite's smaller window, rounded up) stand as in 11-15. Nothing else differs; nothing is stronger. *)
(* s5 (      ,                 ),             Orig/ EDITION r0 over the mover's twin                                  (kept beside as .source), IN THE
   CONTRACT ROUND (ArmStmtA r4: the conjunct is `ac_sp F - 32 <= al_top (ac_L F)`;             's rulings on the site
   texts): the premise on the stacked words' top is `sp + 8 * zlength stw <= ac_sp F - 32` (it was `<= ac_sp F`). A caller closes the premise by `lia` from where its sp stands (at or below
   ac_s1 F = ac_sp F - 704). Nothing else differs. By                             (set A). *)
(* reloc14 fe552adee80255d7b303aaec5712d009 *)
(*        (ASan note site, r0 STATEMENT           , over ArmStmtA r11 and PenvA r2;          , from        's draft
                                  4a22f9fb): note_siteA_stmt, an arm's call of dsl_note (dsl_vnote_v true: vsnprintf
   into a 240-byte line, then fwrite to stdout) from inside dsl_step's frame. The twin of U's                        ,
   in A_hsiteS's form. What differs from        's draft:
   - the A image's printf predicates are fixed: a format, and every %s argument, is a row of PenvA's table
     (A_SPINE_STRS, r2 holds every dsl.c string), so MemInvAc's penvA gives snprintf's astr_ok for it; both are
     decidable on concrete text (vm_compute), as U's fmt_static / args_static are;
   - A_DSL_NOTE and NOTE_STACK_A are fixed: dsl_note at [a1115]; below the call's sp the note uses dsl_note's frame
     (128, realigned to 32), dsl_vnote_v's (128, realigned to 32) and then vsnprintf's VSN6A_STK 16384 (fwrite's and
     the runtime entries' windows are smaller), 16672 bytes in all, rounded up to 20480;
   - the stack premise is against the zero-shadow window MemInvAc gives (stk_shz0 (ac_sp F) ARM_STACK_A), as
     hput_siteA's is;
   - dsl_note and dsl_vnote_v take fake frames of classes 0 and 3 (__asan_stack_malloc_0 / _3), so the context must
     have a free frame of each class (FrameOccA.sm_free; an arm calls the site at push_fkA F F'blk, with dsl_step's own
     class-3 frame among ac_fk);
   - the post also gives the note's window (munch noteWA) with wmono, for what an arm holds outside the invariant
     (U's noteA_post gives munch noteW_A);
   - vnote_dA is U_fr_note.vnote_d restated over the ASan D-state (       's ArmKit25A.vnote_d is not laid).
   Statement only; the proof is       's next. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require U_vnote.   (* r2: the DU Tr2 port (vnote_vmc / vnote_emitted, same names) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.
Local Notation wz z := (Z_to_bv 64 z).

(** dsl_note's entry on the s16 ASan image, and the stack the note uses below the call's sp *)
Definition A_DSL_NOTE : Z := AddrA.f_dsl_note.
Definition NOTE_STACK_A : Z := 20480.

(** [s] at [a] is a row of PenvA's table *)
Definition strs_hasA (a : Z) (s : list Z) : bool :=
  existsb (fun p => (fst p =? a) && (if list_eq_dec Z.eq_dec (snd p) s then true else false)) A_SPINE_STRS.

(** the format [fmt] (NUL included, as Printf_lines.renders takes it) at [A]: a table row with its NUL, every
    conversion modelled (U's Pf_iface.fmt_static, with the table for the image bytes) *)
Definition fmt_staticA (A : Z) (fmt : list Z) : bool :=
  strs_hasA A (removelast fmt) && (last fmt 1 =? 0) && PL.pass1_ok fmt.

(** the variadic arguments, one 8-byte slot each, in order: a %s argument is a table row (U's Pf_iface.arg_static;
    the numeric ones as CalleeSnp6a.aarg_ok) *)
Definition arg_staticA (w : word) (a : PL.parg) : Prop :=
  match a with
  | PL.PA_s s => strs_hasA (bv_unsigned w) s = true
  | PL.PA_i i => -2^31 <= i < 2^31 /\ bv_unsigned w mod 2^32 = i mod 2^32
  | PL.PA_u u => 0 <= u < 2^32 /\ bv_unsigned w mod 2^32 = u
  | PL.PA_li i => -2^63 <= i < 2^63 /\ bv_unsigned w = i mod 2^64
  | PL.PA_lu u => 0 <= u < 2^64 /\ bv_unsigned w = u
  | PL.PA_g _ => False
  end.
Fixpoint args_staticA (slots : list word) (args : list PL.parg) : Prop :=
  match args with
  | [] => True
  | a :: args' => match slots with
                  | [] => False
                  | w :: slots' => arg_staticA w a /\ args_staticA slots' args'
                  end
  end.

(** the D-state after a note (DU/Sp/U_fr_note.vnote_d over the ASan D-state) *)
Definition vnote_dA (fold : bool) (l : list Z) (d : DS) : DS :=
  let n := zlength l in
  let d1 := sd_digest (sd_out_bytes d (d_out_bytes d + n)) (if fold then fnv_fold (d_digest d) l else d_digest d) in
  if d_terse d then d1
  else if 262144 <? d_out_written d + n then d1
  else sd_out (sd_out_written d1 (d_out_written d1 + n)) (l :: d_out d1).

Section NoteSiteA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  #[local] Abbreviation MINVC := (MemInvAc librep hp AI glob_shzA).

  (** what the note may write: the stack below the call's sp and its shadow, the fake region (dsl_note's and
      dsl_vnote_v's frames) and its shadow, V's three output cells (out_bytes, out_written, digest), the stdout FILE
      and its buffer *)
  Definition noteWA (F : actxA) (sp : Z) : list (Z * Z) :=
    [(ac_lo F, sp); (shadow_of (ac_lo F), shadow_of sp);
     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake (ac_L F),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake (ac_L F) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ);
     (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake (ac_L F)),
      shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake (ac_L F))
        + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ / 8);
     (V_A F + 144, V_A F + 168); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)].

  (** what an arm gets back: the dsl_step frame's callee-saved registers, sp, gp and tp, the invariant at the noted
      state with V's output cells advanced, the arm-level preservation over V's window, the note's window, and every
      byte at or above sp (the arm's frame cells, dsl_step's frame) *)
  Definition note_postA (F : actxA) (d : DS) (c : vmc) (line : list Z) (m : mem) (sp : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (r : unit * DS) (s' : PStateA) (RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR' (ret_pc x1) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ snd r = vnote_dA true line d
      /\ MINVC F RNG' (snd r) s' m'
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc 1 c line
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_emitted c (zlength line)))
      /\ presFA AI F (winVA F) m m'
      /\ munch (noteWA F sp) m m' /\ wmono psegs m m'
      /\ (forall a, sp <= a < 2^64 -> m' (Mem.wa a) = m (Mem.wa a)).

  Definition note_siteA_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem)
           (c : vmc) (fmt line : list Z) (args : list PL.parg) (A sp : Z) (stw : list word)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MINVC F RNG d s m c ->
      (* a free fake frame of each class the note takes (dsl_note: 0, dsl_vnote_v: 3) *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
      (* the call's sp: the note's stack inside MemInvAc's zero-shadow window; the stacked varargs at sp *)
      ac_sp F - ARM_STACK_A + NOTE_STACK_A <= sp -> sp + 8 * zlength stw <= ac_sp F - 32 -> sp mod 16 = 0 ->
      bytes_at psegs m sp (u64s stw) ->
      (* the line: the format and its arguments, its text (U's premises) *)
      fmt_staticA A fmt = true -> args_staticA ([x12; x13; x14; x15; x16; x17] ++ stw) args ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines.renders fmt args line ->
      PL.fp_calls (length fmt) fmt args = [] ->
      1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
      d_out_bytes d + 239 < 2^63 -> frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (znote psa_so set_so_psa line d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                              /\ note_postA F d c line m sp x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz A) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_DSL_NOTE) fc None m (seg_rom psegs)).
End NoteSiteA.
